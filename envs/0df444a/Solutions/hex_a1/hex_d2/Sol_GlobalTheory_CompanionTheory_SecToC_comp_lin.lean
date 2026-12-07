-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecToC.comp_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:53.678399+00:00
-- url     : https://prove2.me/submissions/601b149b-627a-4ccb-8925-1b8e591865ae

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B
namespace GlobalTheory.CompanionTheory.SecToC
theorem _root_.solution {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →ₗ[ℝ] E) (hL : LinearMap.det L ≠ 0) (F : E → V) :
    (∫ x, F (L x) ∂μ = |(LinearMap.det L)⁻¹| • ∫ x, F x ∂μ) ∧
      (Integrable F μ → Integrable (fun x => F (L x)) μ) := by
  let e : E ≃ₜ E := (LinearMap.equivOfDetNeZero L hL).toContinuousLinearEquiv.toHomeomorph
  have hef : (e : E → E) = L := rfl
  have hmap : Measure.map L μ = ENNReal.ofReal |(LinearMap.det L)⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hL
  have hpos : 0 ≤ |(LinearMap.det L)⁻¹| := abs_nonneg _
  constructor
  · have h1 : ∫ x, F (L x) ∂μ = ∫ y, F y ∂(Measure.map L μ) := by
      rw [← hef, e.measurableEmbedding.integral_map]
    rw [h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal hpos]
  · intro hF
    have h2 : Integrable F (Measure.map L μ) := by
      rw [hmap]
      exact hF.smul_measure ENNReal.ofReal_ne_top
    rw [← hef] at h2
    exact (e.measurableEmbedding.integrable_map_iff.1 h2)
end GlobalTheory.CompanionTheory.SecToC
