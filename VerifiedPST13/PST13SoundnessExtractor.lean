import Mathlib.Tactic.Ring

/-!
# PST13 soundness: Koszul syzygies versus value binding

Quotient witnesses for the ideal membership

`f(X, Y) - y = q1 * (X - u) + q2 * (Y - v)`

are not unique once two or more variables are opened together: the Koszul
syzygy `(Y - v, -(X - u))` can be added to any witness. Evaluating at the
secret point `(u, v)` kills every such witness, so the opened value is still
unique. If the secret coordinate `τ1` is known and invertible away from `u`,
the same identity lets a prover hit any forged value.
-/

namespace VerifiedPST13.PST13SoundnessExtractor

variable {R : Type*} [CommRing R]

/-- Koszul syzygy: shifting quotients by `h * (Y - v, -(X - u))` preserves the combination. -/
theorem koszul_syzygy_quotient_nonunique (q1 q2 h X Y u v : R) :
    let q1' := q1 + h * (Y - v)
    let q2' := q2 - h * (X - u)
    q1' * (X - u) + q2' * (Y - v) = q1 * (X - u) + q2 * (Y - v) := by
  ring

/-- Over `ℤ`, the syzygy with `h = 1` at `(X, Y) = (2, 3)` and `(u, v) = (0, 0)`
moves the first quotient by `3`, so PST13 witnesses are not unique. -/
theorem concrete_distinct_pst13_quotients :
    let u : ℤ := 0
    let v : ℤ := 0
    let X : ℤ := 2
    let Y : ℤ := 3
    let h : ℤ := 1
    let q1 : ℤ := 0
    let q2 : ℤ := 0
    let q1' := q1 + h * (Y - v)
    let q2' := q2 - h * (X - u)
    q1' = q1 + 3 ∧ q1' ≠ q1 ∧ (q1, q2) ≠ (q1', q2') ∧
      q1' * (X - u) + q2' * (Y - v) = q1 * (X - u) + q2 * (Y - v) := by
  decide

/-- Every quotient witness vanishes at the secret point, so the opened value is unique. -/
theorem pst13_value_binding_despite_syzygy
    (fuv y1 y2 q1 q2 q1' q2' u v : R)
    (h1 : fuv - y1 = q1 * (u - u) + q2 * (v - v))
    (h2 : fuv - y2 = q1' * (u - u) + q2' * (v - v)) :
    y1 = y2 := by
  have h1' : fuv - y1 = 0 := by
    simpa [sub_self, mul_zero, add_zero] using h1
  have h2' : fuv - y2 = 0 := by
    simpa [sub_self, mul_zero, add_zero] using h2
  have hy1 : y1 = fuv := (sub_eq_zero.mp h1').symm
  have hy2 : y2 = fuv := (sub_eq_zero.mp h2').symm
  exact hy1.trans hy2.symm

/-- Knowing an inverse of `(τ1 - u)` forges any `y'`. At `τ1 = u` the linear
mismatch `(τ1 - u) * δ` forces the opened value to be the committed evaluation. -/
theorem pst13_trapdoor_leak_forgery
    (f_tau y' δ inv τ1 τ2 u v : R) :
    (τ1 = u → f_tau - y' = (τ1 - u) * δ → y' = f_tau) ∧
      ((τ1 - u) * inv = 1 →
        f_tau - y' =
          ((f_tau - y') * inv) * (τ1 - u) + (0 : R) * (τ2 - v)) := by
  constructor
  · intro hτ hmis
    rw [hτ, sub_self, zero_mul] at hmis
    exact (sub_eq_zero.mp hmis).symm
  · intro hinv
    calc
      f_tau - y' = (f_tau - y') * 1 := (mul_one (f_tau - y')).symm
      _ = (f_tau - y') * ((τ1 - u) * inv) := by rw [hinv]
      _ = (f_tau - y') * (inv * (τ1 - u)) := by rw [mul_comm (τ1 - u) inv]
      _ = ((f_tau - y') * inv) * (τ1 - u) := (mul_assoc (f_tau - y') inv (τ1 - u)).symm
      _ = ((f_tau - y') * inv) * (τ1 - u) + 0 := (add_zero _).symm
      _ = ((f_tau - y') * inv) * (τ1 - u) + 0 * (τ2 - v) := by rw [zero_mul]

end VerifiedPST13.PST13SoundnessExtractor
