-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.SimpM.lint_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:38:31.946811+00:00
-- url     : https://prove2.me/submissions/6c16a23c-2c98-4f70-bfe8-ae53815afe06

import Mathlib
import Definitions.hex_70.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_SimpBdM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage PositivityTheory.KB.LocalOverlapAverage.SimpM
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
namespace PositivityTheory.KB.LocalOverlapAverage.SimpM
theorem _root_.solution (μ : Measure V) [μ.IsAddHaarMeasure] (T : V →ₗ[ℝ] V) (hT : LinearMap.det T ≠ 0) (c : V)
    {G : V → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (T x + c) ∂μ = ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ x, G x ∂μ := by
  have hTc : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hT
  have h1 : ∫⁻ x, G (T x + c) ∂μ = ∫⁻ x, G (x + c) ∂(Measure.map T μ) :=
    (lintegral_map (f := fun x => G (x + c)) (hG.comp (measurable_add_const c)) hTc.measurable).symm
  rw [h1, hmap, lintegral_smul_measure, lintegral_add_right_eq_self (fun x => G x) c, smul_eq_mul]
end PositivityTheory.KB.LocalOverlapAverage.SimpM
