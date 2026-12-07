-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTateConv.integrable_mulR_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:20:54.297247+00:00
-- url     : https://prove2.me/submissions/b845b8b4-05f8-4f4b-895c-c2bc642a05f3

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Theorems.hex_71.hex_eb.Thm_GlobalTheory_CompanionTheory_RealTateConv_range_units_val
import Theorems.hex_b0.hex_2a.Thm_GlobalTheory_CompanionTheory_RealTateConv_measurableEmbedding_units_val
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Ad3 Set Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTateConv
namespace GlobalTheory.CompanionTheory.RealTateConv
theorem _root_.solution (g : ℝ → ℂ) :
    Integrable (fun a : ℝˣ => g a) mulR ↔ Integrable (fun x : ℝ => |x|⁻¹ • g x) volume := by
  have hm := measurableEmbedding_units_val
  have hρ : Measurable fun x : ℝ => ENNReal.ofReal |x|⁻¹ := measurable_abs.inv.ennreal_ofReal
  have hfull : (volume.withDensity fun x : ℝ => ENNReal.ofReal |x|⁻¹).restrict
      (Set.range (Units.val : ℝˣ → ℝ)) = volume.withDensity fun x : ℝ => ENNReal.ofReal |x|⁻¹ := by
    rw [range_units_val]
    apply Measure.restrict_eq_self_of_ae_mem
    exact (withDensity_absolutelyContinuous _ _).ae_le (compl_mem_ae_iff.2 (measure_singleton 0))
  have h1 : Integrable (fun a : ℝˣ => g a) mulR ↔
      Integrable g (volume.withDensity fun x : ℝ => ENNReal.ofReal |x|⁻¹) := by
    rw [← hfull, ← hm.map_comap, hm.integrable_map_iff]
    rfl
  rw [h1, integrable_withDensity_iff_integrable_smul' hρ
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (inv_nonneg.2 (abs_nonneg _))]
end GlobalTheory.CompanionTheory.RealTateConv
