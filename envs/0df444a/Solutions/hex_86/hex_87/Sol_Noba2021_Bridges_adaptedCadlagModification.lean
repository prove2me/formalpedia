-- Prove2me | solution 1 for Noba2021.Bridges.adaptedCadlagModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:18:43.737507+00:00
-- url     : https://prove2.me/submissions/4be89b87-8287-4bd5-9361-dfe271c2b084

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Adapted F Z ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = M.X t ω) := by
  classical
  obtain ⟨N,hNsub,hNm,hNzero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp M.levy.cadlag_ae)
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ N then 0 else M.X t ω
  have hnF (t : ℝ≥0) : MeasurableSet[F t] N := by
    rw [M.natural t]
    exact MeasurableSpace.le_def.mp le_sup_right _
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hNzero,Subset.rfl⟩)
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro t
    exact Measurable.ite (hnF t) measurable_const (M.adapted t)
  · funext ω
    simp [Z,M.levy.start_zero]
  · intro ω
    by_cases h : ω ∈ N
    · have hc : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)) :=
        fun _ => ⟨continuousWithinAt_const, 0, tendsto_const_nhds⟩
      simpa [Z,h] using hc
    · have hX : IsCadlag (fun t => M.X t ω) := by
        by_contra hb
        exact h (hNsub hb)
      simpa [Z,h] using hX
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNzero] with ω hω
    exact fun t => if_neg hω
