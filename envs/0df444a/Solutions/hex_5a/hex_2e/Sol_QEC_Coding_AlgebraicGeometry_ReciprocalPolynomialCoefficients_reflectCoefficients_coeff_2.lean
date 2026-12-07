-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.ReciprocalPolynomialCoefficients.reflectCoefficients_coeff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:47:25.730512+00:00
-- url     : https://prove2.me/submissions/373b8a62-c9cf-40b8-9d37-f3449cd12ed3

import Mathlib.Algebra.Polynomial.Reverse
import Definitions.hex_e3.hex_f2.Def_QEC_Coding_AlgebraicGeometry_Places_ReciprocalPolynomialCoefficients
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.ReciprocalPolynomialCoefficients
noncomputable section
open scoped Polynomial
variable {k : Type*} [Field k]
theorem solution (m : ℕ) (Φ : Polynomial (Polynomial k)) (i : ℕ) :
    (reflectCoefficients m Φ).coeff i = (Φ.coeff i).reflect m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
