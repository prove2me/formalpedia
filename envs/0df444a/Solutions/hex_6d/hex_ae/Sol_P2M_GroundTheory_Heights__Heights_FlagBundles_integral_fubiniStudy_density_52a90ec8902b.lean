-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integral_fubiniStudy_density_52a90ec8902b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:03:38.749808+00:00
-- url     : https://prove2.me/submissions/243b6727-e179-4286-8754-8330b5018664

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_e2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PCompactPairCurveForm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c2.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_integral_complex_norm_pow_div_c13acad093c9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped ComplexConjugate
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution :
    ∫ z : ℂ, Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2 = 1 := by
  have h := (integral_complex_norm_pow_div 1 one_pos 0 0).2
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, zero_add, one_pow, div_one,
    mul_one, Nat.reduceAdd, one_div] at h
  have e : (fun z : ℂ => Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2) =
      fun z => Real.pi⁻¹ * ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    funext z; rw [div_eq_mul_inv]
  rw [e, integral_const_mul, h, Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
  exact inv_mul_cancel₀ Real.pi_ne_zero
end GroundTheory.Heights₂.Heights.FlagBundles
