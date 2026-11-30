-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:58:21.524739+00:00
-- url     : https://prove2.me/submissions/d32e5420-d7ba-4d80-b46e-573d85696c65

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
import Theorems.hex_e0.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_gMixed_one_576744d55c0a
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
theorem _root_.solution (h0 : FibreConstantClosedForm.Statement) :
    Integrable (fun p : Sphere2 × Sphere2 => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ) pairMeasure := by
  have h1 : fibreConstant 1 ≠ 0 := by
    intro h
    have := h0.2.1
    rw [h] at this
    norm_num at this
  by_contra hni
  apply h1
  rw [fibreConstant, gMixed_one]
  simp only [map_one, mul_one]
  exact integral_undef hni
end GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant
