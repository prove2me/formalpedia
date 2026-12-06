-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.stoppedStateProductFromIndicators
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:30:14.097546+00:00
-- url     : https://prove2.me/submissions/303575ad-bbeb-4932-9044-e5f943e4e1e6

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic

open MeasureTheory Set
set_option autoImplicit false

/-- Upgrade independence of every measurable stopped-past event and the
future path into independence of a complete measurable stopped-state mark
and the future path, even under a finite restricted measure. -/
theorem solution {Ω M S : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [MeasurableSpace S] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ρ : Measure S) [IsFiniteMeasure ρ] (Y : Ω → M) (Z : Ω → S)
    (hY : Measurable Y) (hZ : AEMeasurable Z μ)
    (hInd : ∀ B : Set M, MeasurableSet B →
      let i := (Y ⁻¹' B).indicator (fun _ : Ω => (1 : ℝ))
      μ.map (fun ω => (i ω,Z ω)) = (μ.map i).prod ρ) :
    μ.map (fun ω => (Y ω,Z ω)) = (μ.map Y).prod ρ := by
  classical
  apply Measure.ext_prod
  intro B C hB hC
  let i := (Y ⁻¹' B).indicator (fun _ : Ω => (1 : ℝ))
  have hi : Measurable i := measurable_const.indicator (hB.preimage hY)
  have hBi : i ⁻¹' {(1 : ℝ)} = Y ⁻¹' B := by
    ext ω
    by_cases h : Y ω ∈ B <;> simp [i, h]
  have hEq := congrArg (fun σ : Measure (ℝ × S) => σ ({(1 : ℝ)} ×ˢ C)) (hInd B hB)
  have hPair : (fun ω => (i ω,Z ω)) ⁻¹' ({(1 : ℝ)} ×ˢ C) =
      (fun ω => (Y ω,Z ω)) ⁻¹' (B ×ˢ C) := by
    rw [mk_preimage_prod, mk_preimage_prod, hBi]
  rw [Measure.map_apply_of_aemeasurable (hi.aemeasurable.prodMk hZ)
      ((measurableSet_singleton _).prod hC),
    Measure.prod_prod, Measure.map_apply hi (measurableSet_singleton _), hBi,
    hPair] at hEq
  rw [Measure.map_apply_of_aemeasurable (hY.aemeasurable.prodMk hZ) (hB.prod hC),
    Measure.prod_prod, Measure.map_apply hY hB]
  exact hEq
