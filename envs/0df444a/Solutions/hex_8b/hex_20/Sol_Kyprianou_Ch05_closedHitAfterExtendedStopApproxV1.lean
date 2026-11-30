-- Prove2me | solution 1 for Kyprianou.Ch05.closedHitAfterExtendedStopApproxV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:31:13.833284+00:00
-- url     : https://prove2.me/submissions/7b01b11c-2c3a-415d-aed9-5753049a7935

import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_a6.hex_ea.Thm_Kyprianou_Ch03_delayedNeighbourhoodClockBoundsV1
import Theorems.hex_31.hex_76.Thm_Kyprianou_Ch03_delayedOpenInfValueInClosedNeighbourhoodV1
import Theorems.hex_d4.hex_fa.Thm_Kyprianou_Ch03_monotoneStoppingSupValuesLimitV1
import Theorems.hex_9e.hex_18.Thm_Kyprianou_Ch03_shrinkingClosedNeighbourhoodLimitV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Shrink open neighbourhoods of a closed target after an arbitrary extended cutoff. The stopping times increase, and quasi-left continuity forces the limiting state into the closed target on the finite-limit event. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (a : Ω → WithTop ℝ≥0) (B : Set ℝ) (hB : IsClosed B)
    (T : ℕ → Ω → WithTop ℝ≥0)
    (hT : ∀ n w, T n w = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧
        X t w ∈ Metric.thickening (1 / ((n : ℝ) + 1)) B}))
    (hStop : ∀ n, IsStoppingTime F (T n)) :
    ∀ᵐ w ∂P, (⨆ n, T n w) = sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ B}) := by
  have hb (w : Ω) : Monotone (fun n => T n w) ∧
      (⨆ n, T n w) ≤ sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ B}) ∧
      a w ≤ ⨆ n, T n w := by
    cases h : a w with
    | top =>
      have he (U : Set ℝ) : {t : ℝ≥0 | a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ U} = ∅ := by
        ext t
        constructor
        · rintro ⟨ht, _⟩
          rw [h] at ht
          exact ((not_le_of_gt (WithTop.coe_lt_top t)) ht).elim
        · exact False.elim
      have ht (n : ℕ) : T n w = ⊤ := by rw [hT, he, image_empty, sInf_empty]
      have he' : {t : ℝ≥0 | (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ B} = ∅ := by
        rw [← h]
        exact he B
      rw [he', image_empty, sInf_empty]
      simp [ht, monotone_const]
    | coe r =>
      let R : ℕ → Ω → WithTop ℝ≥0 := fun n v =>
        sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 |
          r ≤ t ∧ X t v ∈ Metric.thickening (1 / ((n : ℝ) + 1)) B})
      have hEq (n : ℕ) : T n w = R n w := by simp only [hT, h, R, WithTop.coe_le_coe]
      simpa only [hEq, h, WithTop.coe_le_coe] using
        Kyprianou.Ch03.delayedNeighbourhoodClockBoundsV1 X B r R (fun _ _ => rfl) w
  have hlim := Kyprianou.Ch03.monotoneStoppingSupValuesLimitV1 P F X hX hF T hStop
    (fun w => (hb w).1)
  filter_upwards [hlim, hX.cadlag_ae] with w hw hcad
  apply le_antisymm (hb w).2.1
  let S : WithTop ℝ≥0 := ⨆ n, T n w
  change _ ≤ S
  by_cases hS : S = ⊤
  · simp [hS]
  have hcoe (v : WithTop ℝ≥0) (hv : v ≠ ⊤) :
      ((v.untopD 0 : ℝ≥0) : WithTop ℝ≥0) = v := by
    induction v using WithTop.recTopCoe with
    | top => exact (hv rfl).elim
    | coe v => rfl
  have ha : a w ≠ ⊤ := ne_top_of_le_ne_top hS (hb w).2.2
  have hfin (n : ℕ) : T n w ≠ ⊤ :=
    ne_top_of_le_ne_top hS (le_iSup (fun n => T n w) n)
  have hmem (n : ℕ) : X ((T n w).untopD 0) w ∈
      Metric.cthickening (1 / ((n : ℝ) + 1)) B := by
    apply Kyprianou.Ch03.delayedOpenInfValueInClosedNeighbourhoodV1
      (fun t => X t w) (fun t => (hcad t).1) B _ ((a w).untopD 0) _
    have heq (t : ℝ≥0) : a w ≤ (t : WithTop ℝ≥0) ↔ (a w).untopD 0 ≤ t := by
      constructor
      · intro ht
        exact WithTop.coe_le_coe.mp ((hcoe _ ha).trans_le ht)
      · intro ht
        exact (hcoe _ ha).symm.trans_le (WithTop.coe_le_coe.mpr ht)
    rw [hcoe _ (hfin n), hT n w]
    simp only [heq]
  have hv : X (S.untopD 0) w ∈ B :=
    Kyprianou.Ch03.shrinkingClosedNeighbourhoodLimitV1 B hB _ _ (hw hS) hmem
  have hs : ((S.untopD 0 : ℝ≥0) : WithTop ℝ≥0) ∈
      ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t : ℝ≥0 |
        a w ≤ (t : WithTop ℝ≥0) ∧ X t w ∈ B}) := by
    refine ⟨S.untopD 0, ⟨?_, hv⟩, rfl⟩
    rw [hcoe S hS]
    exact (hb w).2.2
  exact (sInf_le hs).trans_eq (hcoe S hS)

