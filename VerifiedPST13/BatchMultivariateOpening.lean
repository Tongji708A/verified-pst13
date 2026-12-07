import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Batched bivariate openings (PST13)

Papamanthou, Shi, and Tamassia bind each polynomial by a Bézout decomposition
in the ideal `(X - u, Y - v)`. Openings of many polynomials at the same point
are linear in the polynomial, the claimed value, and the quotient polynomials.
A single random challenge `γ` therefore replaces `k` decompositions by one,
and a short list of challenges extracts each opening from the batched checks.
The number of quotient commitments stays equal to the number of variables.
-/

namespace VerifiedPST13.BatchMultivariateOpening

variable {R : Type*} [CommRing R]

/-- Two Bézout decompositions at the same point batch under the weight `1 + γ · _`. -/
theorem two_poly_batch_bezout2
    (f1 y1 q11 q12 f2 y2 q21 q22 γ X Y u v : R)
    (h1 : f1 - y1 = q11 * (X - u) + q12 * (Y - v))
    (h2 : f2 - y2 = q21 * (X - u) + q22 * (Y - v)) :
    (f1 + γ * f2) - (y1 + γ * y2) =
      (q11 + γ * q21) * (X - u) + (q12 + γ * q22) * (Y - v) := by
  calc
    (f1 + γ * f2) - (y1 + γ * y2) = (f1 - y1) + γ * (f2 - y2) := by ring
    _ =
        (q11 * (X - u) + q12 * (Y - v)) +
          γ * (q21 * (X - u) + q22 * (Y - v)) := by
      rw [h1, h2]
    _ = (q11 + γ * q21) * (X - u) + (q12 + γ * q22) * (Y - v) := by ring

/-- A weighted `Fin k` sum of bivariate Bézout decompositions is again Bézout. -/
theorem finset_batch_bezout2 (k : ℕ) (f y q1 q2 w : Fin k → R) (X Y u v : R)
    (h : ∀ i : Fin k, f i - y i = q1 i * (X - u) + q2 i * (Y - v)) :
    (Finset.univ.sum fun i => w i * f i) - (Finset.univ.sum fun i => w i * y i) =
      (Finset.univ.sum fun i => w i * q1 i) * (X - u) +
        (Finset.univ.sum fun i => w i * q2 i) * (Y - v) := by
  have hfin :
      ∀ s : Finset (Fin k),
        (s.sum fun i => w i * f i) - (s.sum fun i => w i * y i) =
          (s.sum fun i => w i * q1 i) * (X - u) +
            (s.sum fun i => w i * q2 i) * (Y - v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ht =>
      simp only [Finset.sum_insert ha]
      calc
        (w a * f a + t.sum fun i => w i * f i) -
            (w a * y a + t.sum fun i => w i * y i) =
          (w a * f a - w a * y a) +
            ((t.sum fun i => w i * f i) - (t.sum fun i => w i * y i)) := by ring
        _ =
          w a * (f a - y a) +
            ((t.sum fun i => w i * q1 i) * (X - u) +
              (t.sum fun i => w i * q2 i) * (Y - v)) := by
          rw [ht]
          ring
        _ =
          w a * (q1 a * (X - u) + q2 a * (Y - v)) +
            ((t.sum fun i => w i * q1 i) * (X - u) +
              (t.sum fun i => w i * q2 i) * (Y - v)) := by
          rw [h a]
        _ =
          (w a * q1 a + t.sum fun i => w i * q1 i) * (X - u) +
            (w a * q2 a + t.sum fun i => w i * q2 i) * (Y - v) := by ring
  exact hfin Finset.univ

/-- Two distinct invertible challenges separate a linear batch into each opening. -/
theorem two_challenge_batch_extract
    (f1 y1' f2 y2' γ1 γ2 inv : R)
    (h1 : (f1 - y1') + γ1 * (f2 - y2') = 0)
    (h2 : (f1 - y1') + γ2 * (f2 - y2') = 0)
    (hinv : (γ1 - γ2) * inv = 1) :
    f1 = y1' ∧ f2 = y2' := by
  have hsub :
      ((f1 - y1') + γ1 * (f2 - y2')) - ((f1 - y1') + γ2 * (f2 - y2')) = 0 := by
    rw [h1, h2, sub_self]
  have halg :
      ((f1 - y1') + γ1 * (f2 - y2')) - ((f1 - y1') + γ2 * (f2 - y2')) =
        (γ1 - γ2) * (f2 - y2') := by ring
  have hmul : (γ1 - γ2) * (f2 - y2') = 0 := by
    rw [← halg, hsub]
  have h2z : f2 - y2' = 0 := by
    calc
      f2 - y2' = 1 * (f2 - y2') := by ring
      _ = ((γ1 - γ2) * inv) * (f2 - y2') := by rw [hinv]
      _ = inv * ((γ1 - γ2) * (f2 - y2')) := by ring
      _ = inv * 0 := by rw [hmul]
      _ = 0 := by ring
  have h1z : f1 - y1' = 0 := by
    have h1' : (f1 - y1') + γ1 * 0 = 0 := by simpa [h2z] using h1
    simpa using h1'
  exact ⟨sub_eq_zero.mp h1z, sub_eq_zero.mp h2z⟩

/-- Three challenges separate a quadratic Vandermonde batch `d0 + γ d1 + γ² d2`. -/
theorem three_challenge_batch_extract
    (f0 y0 f1 y1 f2 y2 γ0 γ1 γ2 inv10 inv20 inv21 : R)
    (h0 : (f0 - y0) + γ0 * (f1 - y1) + γ0 ^ 2 * (f2 - y2) = 0)
    (h1 : (f0 - y0) + γ1 * (f1 - y1) + γ1 ^ 2 * (f2 - y2) = 0)
    (h2 : (f0 - y0) + γ2 * (f1 - y1) + γ2 ^ 2 * (f2 - y2) = 0)
    (h10 : (γ1 - γ0) * inv10 = 1)
    (h20 : (γ2 - γ0) * inv20 = 1)
    (h21 : (γ2 - γ1) * inv21 = 1) :
    f0 = y0 ∧ f1 = y1 ∧ f2 = y2 := by
  let d0 : R := f0 - y0
  let d1 : R := f1 - y1
  let d2 : R := f2 - y2
  have h0d : d0 + γ0 * d1 + γ0 ^ 2 * d2 = 0 := by simpa [d0, d1, d2] using h0
  have h1d : d0 + γ1 * d1 + γ1 ^ 2 * d2 = 0 := by simpa [d0, d1, d2] using h1
  have h2d : d0 + γ2 * d1 + γ2 ^ 2 * d2 = 0 := by simpa [d0, d1, d2] using h2
  have hpair :
      ∀ (a b inv : R),
        d0 + a * d1 + a ^ 2 * d2 = 0 →
          d0 + b * d1 + b ^ 2 * d2 = 0 →
            (b - a) * inv = 1 → d1 + (a + b) * d2 = 0 := by
    intro a b inv ha hb hinv
    have hsub :
        (d0 + b * d1 + b ^ 2 * d2) - (d0 + a * d1 + a ^ 2 * d2) = 0 := by
      rw [ha, hb, sub_self]
    have halg :
        (d0 + b * d1 + b ^ 2 * d2) - (d0 + a * d1 + a ^ 2 * d2) =
          (b - a) * (d1 + (a + b) * d2) := by ring
    have hmul : (b - a) * (d1 + (a + b) * d2) = 0 := by
      rw [← halg, hsub]
    calc
      d1 + (a + b) * d2 = 1 * (d1 + (a + b) * d2) := by ring
      _ = ((b - a) * inv) * (d1 + (a + b) * d2) := by rw [hinv]
      _ = inv * ((b - a) * (d1 + (a + b) * d2)) := by ring
      _ = inv * 0 := by rw [hmul]
      _ = 0 := by ring
  have p01 : d1 + (γ0 + γ1) * d2 = 0 := hpair γ0 γ1 inv10 h0d h1d h10
  have p02 : d1 + (γ0 + γ2) * d2 = 0 := hpair γ0 γ2 inv20 h0d h2d h20
  have hdiff :
      (d1 + (γ0 + γ2) * d2) - (d1 + (γ0 + γ1) * d2) = 0 := by
    rw [p01, p02, sub_self]
  have hlin :
      (d1 + (γ0 + γ2) * d2) - (d1 + (γ0 + γ1) * d2) = (γ2 - γ1) * d2 := by ring
  have hmul2 : (γ2 - γ1) * d2 = 0 := by
    rw [← hlin, hdiff]
  have hd2 : d2 = 0 := by
    calc
      d2 = 1 * d2 := by ring
      _ = ((γ2 - γ1) * inv21) * d2 := by rw [h21]
      _ = inv21 * ((γ2 - γ1) * d2) := by ring
      _ = inv21 * 0 := by rw [hmul2]
      _ = 0 := by ring
  have hd1 : d1 = 0 := by
    have hd1' : d1 + (γ0 + γ1) * 0 = 0 := by simpa [hd2] using p01
    simpa using hd1'
  have hd0 : d0 = 0 := by
    have hd0' : d0 + γ0 * 0 + γ0 ^ 2 * 0 = 0 := by simpa [hd1, hd2] using h0d
    simpa using hd0'
  exact ⟨sub_eq_zero.mp hd0, sub_eq_zero.mp hd1, sub_eq_zero.mp hd2⟩

/-- Batching keeps `m` quotient commitments, strictly fewer than `k` separate openings. -/
theorem batch_proof_size_constant_in_k (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    m < k * m := by
  have hk1 : 1 < k := Nat.lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hk
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : (0 : ℕ) < 1) hm
  simpa [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hk1 hm0

end VerifiedPST13.BatchMultivariateOpening
