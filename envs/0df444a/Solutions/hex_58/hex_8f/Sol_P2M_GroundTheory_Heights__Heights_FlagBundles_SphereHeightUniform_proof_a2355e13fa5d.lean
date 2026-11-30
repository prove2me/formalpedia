-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereHeightUniform_proof_a2355e13fa5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:26:08.285051+00:00
-- url     : https://prove2.me/submissions/ba48a29d-536e-409f-b77a-f88982179368

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_49.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsIntervalMoments
import Definitions.hex_47.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSpherePowerMean
import Definitions.hex_fb.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereHeightUniform
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereHeightUniform
theorem _root_.solution (hM : IntervalMomentsDetermine.Statement)
    (hP : SpherePowerMean.Statement) : SphereHeightUniform.Statement := by
  intro u hu
  have hc : Continuous fun n : Sphere2 => ⟪u, (n : E3)⟫_ℝ :=
    continuous_const.inner continuous_subtype_val
  have hfin : IsFiniteMeasure ((2⁻¹ : ENNReal) • (volume : Measure ℝ).restrict (Set.Icc (-1) 1)) :=
    ⟨by simp [ENNReal.mul_lt_top]⟩
  refine hM _ _ inferInstance hfin ?_ ?_ ?_
  · rw [Measure.map_apply hc.measurable measurableSet_Icc.compl]
    convert measure_empty (μ := sphereMeasure)
    ext n
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not]
    have h1 := abs_real_inner_le_norm u (n : E3)
    rw [hu, one_mul, show ‖(n : E3)‖ = 1 from by simp] at h1
    exact abs_le.mp h1
  · simp [Measure.restrict_apply measurableSet_Icc.compl]
  · intro k
    rw [integral_map hc.measurable.aemeasurable (continuous_pow k).aestronglyMeasurable,
      hP u hu k, integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simp [smul_eq_mul]
end SphereHeightUniform
end GroundTheory.Heights₂.Heights.FlagBundles
