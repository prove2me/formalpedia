-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvOriginPointReturnSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:40:50.20877+00:00
-- url     : https://prove2.me/submissions/78681f79-7073-4356-a6c1-be2abe149bbc

import Theorems.hex_bc.hex_04.Thm_Kyprianou_Ch08_StageB_bvOriginPointReturnComplete
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Exact bounded-variation origin case of Exercise 8.7(iv) for the
    original Chapter 8 probability space and every nonnegative discount. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (p : ℝ) (hp : 0 ≤ p)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure) :
    (∫ w, discountedAt p (hitNegative D.X 0 w) ∂P) =
      1-selectedRightSlope ψ (Phi ψ p) / bvDrift (-D.triplet.drift) D.triplet.levyMeasure := by
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc,hX,hTrip,hG⟩ := sourceSNModelCompletionV1 Ω P D
  let j : NullMeasurableSpace Ω P → Ω := fun w => w
  have hJ : Measurable j := fun _ hs => hs.nullMeasurableSet
  have hMap : P.completion.map j = P := by
    ext B hB
    rw [Measure.map_apply hJ hB]
    rfl
  have hψc : IsLaplaceExponent (SpectrallyNegativeModel.toData P.completion Dc) ψ := by
    intro b t hb ht
    obtain ⟨hi,he⟩ := hψ b t hb ht
    let G : Ω → ℝ := fun w => Real.exp (b*D.X t w)
    have hI : Integrable G P := hi
    have hMeas : AEStronglyMeasurable G (P.completion.map j) := by
      rw [hMap]
      exact hI.aestronglyMeasurable
    have hIc : Integrable (G ∘ j) P.completion := by
      apply (integrable_map_measure hMeas hJ.aemeasurable).1
      simpa only [hMap] using hI
    have hEq : (∫ w, G w ∂P) = ∫ w, G (j w) ∂P.completion := by
      simpa only [hMap] using integral_map hJ.aemeasurable hMeas
    change Integrable (fun w => Real.exp (b*Dc.X t w)) P.completion ∧
      ψ b = Real.log (∫ w, Real.exp (b*Dc.X t w) ∂P.completion) / (t : ℝ)
    rw [hX]
    change Integrable (G ∘ j) P.completion ∧
      ψ b = Real.log (∫ w, (G ∘ j) w ∂P.completion) / (t : ℝ)
    refine ⟨hIc,?_⟩
    change ψ b = Real.log (∫ w, G (j w) ∂P.completion) / (t : ℝ)
    rw [← hEq]
    exact he
  have hBVc : HasBoundedVariationTriplet Dc.gaussianCoefficient Dc.triplet.levyMeasure := by
    simpa only [HasBoundedVariationTriplet,hG,hTrip] using hBV
  have hi := bvOriginPointReturnComplete (NullMeasurableSpace Ω P) P.completion Dc ψ W hψc hW p hp hBVc
  rw [hX,hTrip] at hi
  have hIc : Integrable (fun w => discountedAt p (hitNegative D.X 0 w)) P.completion := hi.1
  have hEq := (realIntegralDescendsFromCompletionV1 P
    (fun w => discountedAt p (hitNegative D.X 0 w)) hIc).2
  rw [← hEq]
  exact hi.2
