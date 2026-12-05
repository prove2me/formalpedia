-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceInfimumUpperStopGeometryCompleteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:36:40.445423+00:00
-- url     : https://prove2.me/submissions/866a553a-7a7d-4fdf-abd3-ae6585611668

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_e8.hex_94.Thm_Kyprianou_Ch08_StageB_infimumReflectedUpperStoppingTimeWithPastNullSetsV1
import Theorems.hex_79.hex_d4.Thm_Kyprianou_Ch08_StageB_infimumReflectedFiniteUpperContactV1
import Theorems.hex_e5.hex_7c.Thm_Kyprianou_Ch08_StageB_infimumReflectionRestartAtCurrentHeightV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem upperOccBddBelow (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ z = f s} := by
  have hn : IsCadlag (fun s => -f s) := by
    intro t
    obtain ⟨y, hy⟩ := (hf t).2
    exact ⟨(hf t).1.neg, ⟨-y, hy.neg⟩⟩
  obtain ⟨b, hb⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => -f s) hn T
  refine ⟨-b, ?_⟩
  rintro z ⟨s, hs, rfl⟩
  have h : -f s ≤ b := hb ⟨s, hs, rfl⟩
  linarith only [h]

theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (D : SpectrallyNegativeModel Ω P) (x a : ℝ) (ha : 0 < a)
    (hx : 0 ≤ x) (hxa : x < a) :
    let τ := reflectedInfExit D.X x a
    (∃ F : Filtration ℝ≥0 m, HasCompletedNaturalFiltration P D F ∧
      (∀ t, Measurable (D.X t)) ∧ MeasureTheory.IsStoppingTime F τ) ∧
    (∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → reflectAtInf D.X x t ω ∈ Icc 0 a) ∧
      ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ t : ℝ≥0,
        reflectAtInf D.X x (r+t) ω =
          reflectAtInf (fun s w => D.X (r+s) w - D.X r w) a t ω) := by
  let τ := reflectedInfExit D.X x a
  have hPaths : ∀ᵐ ω ∂P,
      (∀ t, ContinuousWithinAt (fun s => D.X s ω) (Ici t) t) ∧
      (∀ t, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = D.X s ω}) := by
    filter_upwards [D.levy.cadlag_ae] with ω hω
    exact ⟨fun t => (hω t).1, upperOccBddBelow (fun s => D.X s ω) hω⟩
  obtain ⟨F,hF,_,hNull,hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  have hτ : MeasureTheory.IsStoppingTime F τ :=
    infimumReflectedUpperStoppingTimeWithPastNullSetsV1 P F D.X x a ha hPast hNull hPaths
  refine ⟨⟨F,hF,fun t => (hPast t t le_rfl).mono (F.le t) le_rfl,hτ⟩, ?_⟩
  obtain ⟨ψ, _, hψ, _⟩ := source_result8_1_v2 Ω P D
  obtain ⟨_, L, hL, _⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  filter_upwards [D.levy.cadlag_ae, hL] with ω hω hLω
  let f : ℝ≥0 → ℝ := fun s => D.X s ω
  have hb := upperOccBddBelow f hω
  have h0 : f 0 = 0 := congrFun D.levy.start_zero ω
  have hNo (t : ℝ≥0) (l : ℝ) (ht : 0 < t) (hl : Tendsto f (𝓝[<] t) (𝓝 l)) : f t ≤ l := by
    have he : f = fun s => L.X s ω := funext fun s => (hLω s).symm
    rw [he] at hl ⊢
    exact L.noPosJumps ω t l ht hl
  have hCt := infimumReflectedFiniteUpperContactV1 f h0
    (fun t => (hω t).1) hb (fun t _ => (hω t).2) hNo x a hx hxa
  constructor
  · intro t ht
    have hLo : 0 ≤ reflectAtInf D.X x t ω := by
      have hMem : f t ∈ {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s} := ⟨t, le_rfl, rfl⟩
      change 0 ≤ f t - min (sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s}) (-x)
      exact sub_nonneg.mpr ((min_le_left _ _).trans (csInf_le (hb t) hMem))
    refine ⟨hLo, ?_⟩
    by_cases ht0 : t = 0
    · subst t
      have hm : {z : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ z = f s} = {0} := by
        ext z
        simp only [le_zero_iff, exists_eq_left, h0, mem_ofPred_eq, mem_singleton_iff]
      change f 0 - min (sInf {z : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ z = f s}) (-x) ≤ a
      rw [h0, hm, csInf_singleton, min_eq_right (neg_nonpos.mpr hx), zero_sub, neg_neg]
      exact hxa.le
    · by_contra! hgt
      have hτt : τ ω ≤ (t : WithTop ℝ≥0) :=
        sInf_le ⟨t, pos_iff_ne_zero.mpr ht0, rfl, hgt⟩
      exact (not_lt_of_ge hτt) ht
  · intro r hr t
    have hbar : reflectAtInf (fun s (_ : Unit) => f s) x r () = a :=
      hCt.2 r hr
    have hL := infimumReflectionRestartAtCurrentHeightV1 f x r t hb
    rw [hbar] at hL
    exact hL
