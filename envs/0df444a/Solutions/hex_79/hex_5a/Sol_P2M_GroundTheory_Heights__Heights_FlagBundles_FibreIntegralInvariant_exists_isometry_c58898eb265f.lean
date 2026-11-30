-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_exists_isometry_c58898eb265f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:09:22.102483+00:00
-- url     : https://prove2.me/submissions/7863848d-f008-4b23-a3dc-585d0f33e613

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
theorem _root_.solution (a : E3) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, a = ‖a‖ • R (EuclideanSpace.single 2 1) := by
  by_cases ha : a = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ E3, by simp [ha]⟩
  · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hu : ‖(EuclideanSpace.single 2 1 : E3)‖ = ‖‖a‖⁻¹ • a‖ := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      simp
    refine ⟨Submodule.reflection (ℝ ∙ ((EuclideanSpace.single 2 1 : E3) - ‖a‖⁻¹ • a))ᗮ, ?_⟩
    rw [Submodule.reflection_sub hu, smul_smul, mul_inv_cancel₀ hn, one_smul]
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
