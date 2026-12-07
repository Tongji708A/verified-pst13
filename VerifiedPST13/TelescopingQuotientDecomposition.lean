import Mathlib.Tactic.Ring

/-!
# Division-free telescoping quotients for bivariate quadratics

A concrete polynomial

`f(X, Y) = c00 + c10*X + c01*Y + c11*X*Y + c20*X^2 + c02*Y^2`

over a commutative ring splits at an arbitrary point `(u, v)` as

`f(X, Y) - f(u, v) = q1(X, Y) * (X - u) + q2(Y) * (Y - v)`.

The quotients are polynomial expressions in the coefficients and the
evaluation point. No division is used. Substituting `(X, Y) = (u, v)`
makes both factors vanish, so the identity binds the evaluation.
-/

namespace VerifiedPST13.TelescopingQuotientDecomposition

variable {R : Type*} [CommRing R]

/-- An affine linear polynomial differs from its value by a constant multiple of `(X - u)`. -/
theorem linear_diff_factor (a b X u : R) :
    (a * X + b) - (a * u + b) = a * (X - u) := by
  ring

/-- Difference of squares factors without division. -/
theorem sq_diff_factor (X u : R) :
    X ^ 2 - u ^ 2 = (X + u) * (X - u) := by
  ring

/-- Bilinear monomial telescopes into the ideal `(X - u, Y - v)`. -/
theorem bilinear_telescope_factor (X Y u v : R) :
    X * Y - u * v = Y * (X - u) + u * (Y - v) := by
  ring

/-- Evaluate `c00 + c10*X + c01*Y + c11*X*Y + c20*X^2 + c02*Y^2`. -/
def evalQuad2 (c00 c10 c01 c11 c20 c02 X Y : R) : R :=
  c00 + c10 * X + c01 * Y + c11 * (X * Y) + c20 * X ^ 2 + c02 * Y ^ 2

/-- Quotient of `(X - u)`. It depends on both indeterminates. -/
def quot1Quad2 (c10 c11 c20 X Y u : R) : R :=
  c10 + c11 * Y + c20 * (X + u)

/-- Quotient of `(Y - v)`. It is independent of `X`. -/
def quot2Quad2 (c01 c11 c02 Y u v : R) : R :=
  c01 + c11 * u + c02 * (Y + v)

/-- Exact Bézout identity for a bivariate quadratic at an arbitrary point. -/
theorem bivariate_quad_bezout_exact (c00 c10 c01 c11 c20 c02 X Y u v : R) :
    evalQuad2 c00 c10 c01 c11 c20 c02 X Y -
        evalQuad2 c00 c10 c01 c11 c20 c02 u v =
      quot1Quad2 c10 c11 c20 X Y u * (X - u) +
        quot2Quad2 c01 c11 c02 Y u v * (Y - v) := by
  unfold evalQuad2 quot1Quad2 quot2Quad2
  ring

/-- A trilinear monomial lies in the ideal `(X - u, Y - v, Z - w)`. -/
theorem trivariate_multilinear_bezout_exact (X Y Z u v w : R) :
    X * Y * Z - u * v * w =
      (Y * Z) * (X - u) + (u * Z) * (Y - v) + (u * v) * (Z - w) := by
  ring

end VerifiedPST13.TelescopingQuotientDecomposition
