-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256MultiplicationDivisor_degree_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T06:09:15.149502+00:00
-- url     : https://prove2.me/submissions/cf3103cf-1297-4564-b83e-a8fcd9145a5e

import Definitions.hex_ce.hex_82.Def_QEC_Coding_AlgebraicGeometry_Towers_ExplicitGarciaStichtenothTower
import Definitions.hex_db.hex_1b.Def_QEC_Coding_AlgebraicGeometry_Codes_NormalClosureDivisor
import Theorems.hex_36.hex_f9.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256MultiplicationCoefficient_upper
import Theorems.hex_80.hex_d8.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256MultiplicationDivisor_degree
import Theorems.hex_59.hex_78.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256GarciaStichtenothAlpha_mul_degree_divisorA
import Theorems.hex_25.hex_59.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256GarciaStichtenothDivisorA_degree_pos
import Theorems.hex_b4.hex_91.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_f256GarciaStichtenothLength_fifteen_dvd

section
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
private theorem fifteen_mul_alpha_fibre_degree (i : ℕ) :
    15 * ((f256GarciaStichtenothAlpha i : ℤ) *
      Divisor.degree GlobalPlace.residueDegree (f256GarciaStichtenothDivisorA i)) =
        f256GarciaStichtenothLength i := by
  rw [f256GarciaStichtenothAlpha_mul_degree_divisorA]
  exact_mod_cast Nat.mul_div_cancel' (f256GarciaStichtenothLength_fifteen_dvd i)
end
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution (i : ℕ) :
    45 * Divisor.degree GlobalPlace.residueDegree (f256MultiplicationDivisor i) ≤
      16 * (f256GarciaStichtenothLength i : ℤ) := by
  rw [f256MultiplicationDivisor_degree]
  have h := mul_le_mul_of_nonneg_right (f256MultiplicationCoefficient_upper i)
    (le_of_lt (f256GarciaStichtenothDivisorA_degree_pos i))
  have hA := fifteen_mul_alpha_fibre_degree i
  have hp := f256GarciaStichtenothDivisorA_degree_pos i
  nlinarith
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
