-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.memLp_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:24:42.020322+00:00
-- url     : https://prove2.me/submissions/5baf66fc-2b0f-425e-b22f-83025f50f2a8

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {t : ℝ} (ht : t < -(Module.finrank ℝ E : ℝ) / 2) :
    MemLp (weight t : E → ℂ) 2 volume := by
  have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := (volume : Measure E))
    (r := -2 * t) (by linarith)
  have hmeas : AEStronglyMeasurable (weight t : E → ℂ) volume :=
    (weight_hasTemperateGrowth (E := E) t).1.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hint.congr (ae_of_all _ fun ξ ↦ ?_)
  simp only [norm_weight]
  rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) 2, ← Real.rpow_mul (by positivity)]
  congr 1; push_cast; ring
end GroundTheory.Automorphic.Sobolev
