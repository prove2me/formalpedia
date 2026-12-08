-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.ReciprocalPolynomialCoefficients.reflectCoefficients_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:07:51.661562+00:00
-- url     : https://prove2.me/submissions/261c97bc-f336-46f2-9e62-e913a6820c15

import Mathlib.Algebra.Polynomial.Reverse
import Definitions.hex_e3.hex_f2.Def_QEC_Coding_AlgebraicGeometry_Places_ReciprocalPolynomialCoefficients
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.ReciprocalPolynomialCoefficients
noncomputable section
open scoped Polynomial
variable {k : Type*} [Field k]
theorem solution (m : ℕ) (Φ : Polynomial (Polynomial k)) (i : ℕ) :
    (reflectCoefficients m Φ).coeff i = (Φ.coeff i).reflect m := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold reflectCoefficients; try unfold coeff; try unfold reflect; first | rfl | omega | ring | norm_num | simp_all | grind)
