# Verified PST13 Multivariate Polynomial Commitments in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-pst13/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-pst13/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Signatures of Correct Computation* by Charalampos Papamanthou, Elaine Shi, and Roberto Tamassia (Theory of Cryptography Conference — TCC 2013, LNCS 7785, pp. 222–242 / [IACR ePrint 2011/587](https://eprint.iacr.org/2011/587)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **PST13** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Multivariate Bézout Remainder Identity (`BezoutMultivariateDivision.lean`)**: Proves over arbitrary `[CommRing R]` that `f(X_1, …, X_m) = y + ∑ q_i(X) (X_i - u_i)` forces `f(u_1, …, u_m) = y` regardless of which quotient tuple `q_i` is supplied!
- **Canonical Telescoping Peeling (`TelescopingQuotientDecomposition.lean`)**: Explicitly constructs `(q_1, q_2, q_3)` for general bivariate/trivariate polynomials by peeling one variable at a time without division!
- **Batched Same-Point Opening (`BatchMultivariateOpening.lean`)**: Proves linearity of quotient witnesses under `∑ γ^j f_j`.
- **Koszul Quotient Non-Uniqueness vs. Evaluation Binding (`PST13SoundnessExtractor.lean`)**: Proves that unlike univariate KZG, PST13 quotient polynomials `(q_1, q_2)` are **never unique** for `m ≥ 2` (`(q_1 + (Y - v), q_2 - (X - u))` is an explicit distinct valid witness!), yet proves `y = f(u, v)` remains strictly unique unless the secret evaluation point `(τ_1, τ_2)` hits a zero locus!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Exact multivariate remainder theorem `f(X) - f(u) = ∑ q_i(X) · (X_i - u_i)` over commutative rings | `bezout2_at_point_forces_eval`, `bezout3_at_point_forces_eval`, `bezoutN_at_point_forces_eval`, `bezoutN_add`, `bezoutN_smul` | [`BezoutMultivariateDivision.lean`](VerifiedPST13/BezoutMultivariateDivision.lean) |
| Constructive variable-by-variable peeling algorithm producing canonical PST13 quotient witnesses | `linear_diff_factor`, `sq_diff_factor`, `bilinear_telescope_factor`, `bivariate_quad_bezout_exact`, `trivariate_multilinear_bezout_exact` | [`TelescopingQuotientDecomposition.lean`](VerifiedPST13/TelescopingQuotientDecomposition.lean) |
| Random `γ`-power linear combination compressing `k` multivariate openings at point `u` into one tuple | `two_poly_batch_bezout2`, `finset_batch_bezout2`, `two_challenge_batch_extract`, `three_challenge_batch_extract`, `batch_proof_size_constant_in_k` | [`BatchMultivariateOpening.lean`](VerifiedPST13/BatchMultivariateOpening.lean) |
| Quotient-polynomial non-uniqueness (`Koszul syzygy` witness!) vs. strict uniqueness of evaluated value `y = f(u)` | `koszul_syzygy_quotient_nonunique`, `concrete_distinct_pst13_quotients`, `pst13_value_binding_despite_syzygy`, `pst13_trapdoor_leak_forgery` | [`PST13SoundnessExtractor.lean`](VerifiedPST13/PST13SoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Koszul Syzygy Non-Uniqueness of Multivariate Quotient Witnesses (`m ≥ 2`, [`PST13SoundnessExtractor.lean`](VerifiedPST13/PST13SoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Unlike univariate KZG (`q(X) = (f(X) - y)/(X - u)` is unique), for `m ≥ 2` variables any Koszul syzygy `q_1' = q_1 + h · (Y - v)`, `q_2' = q_2 - h · (X - u)` satisfies the exact same verification identity—breaking naive strong-unforgeability assumptions on opening proofs!
   - **Our Solution**: We construct explicit distinct valid quotient pairs `(q_1, q_2) ≠ (q_1', q_2')` and prove that **value binding** (`y = y'`) still holds unconditionally at `X = u, Y = v` and under `q`-SDH/discrete-log evaluation away from zero-divisors.
2. **Division-Free Remainder Extraction Over Non-Field Rings ([`TelescopingQuotientDecomposition.lean`](VerifiedPST13/TelescopingQuotientDecomposition.lean))**:
   - **Open Problem During Verification**: Multivariate polynomial division depends on monomial order, whereas `(X_i - u_i)` is monic in `X_i`.
   - **Our Solution**: We prove exact division-free telescoping over any `[CommRing R]`.

## Scope

This repository mechanizes multivariate Bézout decomposition, constructive telescoping quotients, Koszul quotient non-uniqueness, batched openings, and evaluation binding of PST13.

## Axiom Audit

[`VerifiedPST13/Audit/Axioms.lean`](VerifiedPST13/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPST13/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_pst13,
  author       = {Xu, Hao},
  title        = {{Verified PST13}: A {Lean~4} Formalization of Multivariate {B\'ezout} Quotient Decomposition, Telescoping Division, Quotient Non-Uniqueness, and Evaluation Binding},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-pst13}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Signatures of Correct Computation* by Charalampos Papamanthou, Elaine Shi, and Roberto Tamassia (Theory of Cryptography Conference — TCC 2013, LNCS 7785, pp. 222–242 / [IACR ePrint 2011/587](https://eprint.iacr.org/2011/587)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
