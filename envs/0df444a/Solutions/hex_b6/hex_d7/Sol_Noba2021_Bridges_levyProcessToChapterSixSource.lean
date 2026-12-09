-- Prove2me | solution 1 for Noba2021.Bridges.levyProcessToChapterSixSource
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:31:02.128656+00:00
-- url     : https://prove2.me/submissions/9badba20-f8ef-4e9e-8722-e114337d9072

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : IsLevyProcess X P) (hM : ∀ t, Measurable (X t)) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by
  refine ⟨hM,?_,?_,?_,?_⟩
  · exact Eventually.of_forall (fun ω => by rw [hX.start_zero])
  · intro s t
    have H := (hX.stationary_increments s t).map_eq
    have h0 : increment X 0 t=X t := by funext ω; simp [increment,hX.start_zero]
    rw [h0] at H
    exact H
  · intro n u hu A hA
    have hI := (hX.indep_increments n u hu.monotone).measure_inter_preimage_eq_mul
      Finset.univ (sets:=A) (fun i _ => hA i)
    have hE : {ω | ∀ i : Fin n, X (u i.succ) ω-X (u i.castSucc) ω∈A i} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), (increment X (u i.castSucc) (u i.succ)) ⁻¹' A i := by
      ext ω
      simp [increment]
    rw [hE,hI]
    rfl
  · filter_upwards [hX.cadlag_ae] with ω ho
    intro t
    exact ⟨(ho t).1,Or.inr (ho t).2⟩
