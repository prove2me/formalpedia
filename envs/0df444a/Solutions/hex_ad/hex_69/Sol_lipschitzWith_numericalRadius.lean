-- Prove2me | solution 1 for lipschitzWith_numericalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:55:32.135309+00:00
-- url     : https://prove2.me/submissions/2c0764a1-d88f-4856-ba09-4660e52040b9

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Seminorm
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_2c.hex_49.Thm_abs_numericalRadius_sub_le_norm
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] mem_numericalRange


attribute [local simp] numericalRadius_neg
attribute [local simp] numericalRadiusSeminorm_apply

set_option autoImplicit false
open Complex
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution :
    LipschitzWith 1 (numericalRadius : (E →L[ℂ] E) → ℝ) := by
  apply LipschitzWith.mk_one
  intro A B
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    abs_numericalRadius_sub_le_norm A B
