-- Prove2me | solution 1 for Mata2024.Bridges.switchAdaptedCadlagModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:41:44.638224+00:00
-- url     : https://prove2.me/submissions/e7c5c555-3073-4bba-9a05-9c517ead5402

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Theorems.hex_00.hex_d7.Thm_Mata2024_Bridges_switchCadlag
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Adapted (S.Fmap i) Z ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂S.Pmap i, ∀ t, Z t ω = S.X t ω) := by
  classical
  have HC : ∀ᵐ ω ∂S.Pmap i, S.X 0 ω = 0 ∧ IsCadlag (fun t => S.X t ω) := by
    filter_upwards [Mata2024.Bridges.switchEpochBracket S hS i,
      Mata2024.Bridges.switchCadlag S hS i] with ω hE hC
    exact ⟨hE.2.2.2.1,hC⟩
  obtain ⟨N,hNsub,hNm,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp HC)
  let Z (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ N then 0 else S.X t ω
  have H := hS
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hF⟩ := H
  have hnF (t : ℝ≥0) : MeasurableSet[S.Fmap i t] N := by
    rw [(hF i).2.2.2 t]
    exact MeasurableSpace.le_def.mp le_sup_right _
      (MeasurableSpace.measurableSet_generateFrom ⟨N,hNm,hNzero,Subset.rfl⟩)
  have hgood (ω : Ω) (h : ω ∉ N) : S.X 0 ω = 0 ∧ IsCadlag (fun t => S.X t ω) :=
    Classical.byContradiction (fun hb => h (hNsub hb))
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro t
    exact Measurable.ite (hnF t) measurable_const ((hF i).1 t)
  · funext ω
    by_cases h : ω ∈ N
    · simp [Z,h]
    · simp [Z,h,(hgood ω h).1]
  · intro ω
    by_cases h : ω ∈ N
    · have hc : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)) :=
        fun _ => ⟨continuousWithinAt_const,0,tendsto_const_nhds⟩
      simpa [Z,h] using hc
    · simpa [Z,h] using (hgood ω h).2
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNzero] with ω hω
    exact fun t => if_neg hω
