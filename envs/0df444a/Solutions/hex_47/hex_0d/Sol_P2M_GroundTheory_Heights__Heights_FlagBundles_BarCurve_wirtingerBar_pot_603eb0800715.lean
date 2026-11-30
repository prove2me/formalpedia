-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtingerBar_pot_603eb0800715
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:55:44.203336+00:00
-- url     : https://prove2.me/submissions/7f267616-8ec2-43fc-b8ed-3e3be574fd0b

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
import Theorems.hex_e7.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_hasFDerivAt_pot_966c4a2c1582
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b7.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_dNormSqSum_single_9c77a9ef8248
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
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
namespace GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
theorem _root_.solution (u : Fin 1 → ℂ) (hu : normSqSum u < 1) :
    wirtingerBar (fun v : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ)) 0 u =
      ((2⁻¹ * (1 - normSqSum u)⁻¹ : ℝ) : ℂ) * u 0 := by
  rw [wirtingerBar, (hasFDerivAt_pot u hu).fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, FunLike.coe_smul,
    Pi.smul_apply, dNormSqSum_single, Complex.ofRealCLM_apply, smul_eq_mul]
  have h1 : (1 * conj (u 0)).re = (u 0).re := by simp
  have h2 : (Complex.I * conj (u 0)).re = (u 0).im := by simp
  rw [h1, h2]
  conv_rhs => rw [← Complex.re_add_im (u 0)]
  push_cast
  ring
end GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
