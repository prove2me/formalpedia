-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.post_contact_full_path_unique
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:19:14.185775+00:00
-- url     : https://prove2.me/submissions/8c981a80-872d-4227-93f6-592154688a6e

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Theorems.hex_3a.hex_d1.Thm_Kyprianou_Ch08_StorageV2_post_contact_workload_unique
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

private theorem regulatorStieltjes_eq_stieltjes {Ω : Type} (R : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => R t ω))
    (hr : ∀ t, ContinuousWithinAt (fun s => R s ω) (Ici t) t) :
    ∃ f : StieltjesFunction ℝ, (⇑f = fun t => R t.toNNReal ω) ∧
      Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω = f.measure := by
  let r : ℝ → ℝ := fun t => R t.toNNReal ω
  have hm' : Monotone r := fun _ _ hab => hm (Real.toNNReal_mono hab)
  refine ⟨hm'.stieltjesFunction, ?_, ?_⟩
  · funext t
    rw [hm'.stieltjesFunction_eq]
    have ht : ContinuousWithinAt r (Ici t) t :=
      (hr t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        (fun _ hs => Real.toNNReal_mono hs)
    rw [← hm'.continuousWithinAt_Ioi_iff_rightLim_eq, continuousWithinAt_Ioi_iff_Ici]
    exact ht
  · unfold Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes
    rw [dif_pos hm']

private theorem eval_measure_inter_of_subset_union_null (μ : Measure ℝ)
    (J C E : Set ℝ) (hE : μ E = 0) (hsub : J ⊆ (J ∩ C) ∪ E) :
    μ (J ∩ C) = μ J := by
  apply le_antisymm (measure_mono inter_subset_left)
  calc
    μ J ≤ μ ((J ∩ C) ∪ E) := measure_mono hsub
    _ ≤ μ (J ∩ C) + μ E := measure_union_le _ _
    _ = μ (J ∩ C) := by rw [hE, add_zero]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ) (hc : 0 < capacity)
    (S T : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hS : ω ∈ S.good) (hT : ω ∈ T.good) (t : ℝ≥0) :
    S.workload t ω = T.workload t ω ∧
    S.lowerRegulator t ω = T.lowerRegulator t ω ∧
    S.upperRegulator t ω = T.upperRegulator t ω := by
  have hY (u : ℝ≥0) := Kyprianou.Ch08.StorageV2.post_contact_workload_unique
    P input initial capacity S T ω hS hT u
  refine ⟨hY t, ?_⟩
  have hSL0 := S.lowerInitiallyZero ω hS
  have hSU0 := S.upperInitiallyZero ω hS
  have hTL0 := T.lowerInitiallyZero ω hT
  have hTU0 := T.upperInitiallyZero ω hT
  have hsc := S.regulatorWorkloadCadlag ω hS
  have htc := T.regulatorWorkloadCadlag ω hT
  obtain ⟨SL, hSL, mSL⟩ := regulatorStieltjes_eq_stieltjes S.lowerRegulator ω
    (S.lowerMonotone ω hS) (fun s => (hsc.2.1 s).1)
  obtain ⟨SU, hSU, mSU⟩ := regulatorStieltjes_eq_stieltjes S.upperRegulator ω
    (S.upperMonotone ω hS) (fun s => (hsc.2.2 s).1)
  obtain ⟨TL, hTL, mTL⟩ := regulatorStieltjes_eq_stieltjes T.lowerRegulator ω
    (T.lowerMonotone ω hT) (fun s => (htc.2.1 s).1)
  obtain ⟨TU, hTU, mTU⟩ := regulatorStieltjes_eq_stieltjes T.upperRegulator ω
    (T.upperMonotone ω hT) (fun s => (htc.2.2 s).1)
  have hsum : SL + TU = TL + SU := by
    ext s
    simp only [StieltjesFunction.add_apply, hSL, hSU, hTL, hTU]
    have hh := hY s.toNNReal
    rw [S.balance _ ω hS, T.balance _ ω hT] at hh
    linarith
  let J := Ioc (0 : ℝ) (t : ℝ)
  let C := {u : ℝ | S.workload u.toNNReal ω = 0}
  let E := {u : ℝ | 0 ≤ u ∧ 0 < S.workload u.toNNReal ω}
  have hE_S : SL.measure E = 0 := mSL ▸ S.lowerPostContact ω hS
  have hE_T : TL.measure E = 0 := by
    have he : E = {u : ℝ | 0 ≤ u ∧ 0 < T.workload u.toNNReal ω} := by
      ext u
      change (0 ≤ u ∧ 0 < S.workload u.toNNReal ω) ↔ (0 ≤ u ∧ 0 < T.workload u.toNNReal ω)
      rw [hY]
    rw [he, ← mTL]
    exact T.lowerPostContact ω hT
  have hsub : J ⊆ (J ∩ C) ∪ E := by
    intro u hu
    rcases eq_or_lt_of_le (S.range u.toNNReal ω hS).1 with he | hp
    · exact Or.inl ⟨hu, he.symm⟩
    · exact Or.inr ⟨hu.1.le, hp⟩
  have h0S : SU.measure (J ∩ C) = 0 := by
    rw [← mSU]
    apply nonpos_iff_eq_zero.mp
    calc
      _ ≤ Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes S.upperRegulator ω
          {s : ℝ | 0 ≤ s ∧ S.workload s.toNNReal ω < capacity} :=
        measure_mono (by
          intro s (hs : s ∈ J ∩ C)
          exact ⟨hs.1.1.le, by rw [show S.workload s.toNNReal ω = 0 from hs.2]; exact hc⟩)
      _ = 0 := S.upperPostContact ω hS
  have h0T : TU.measure (J ∩ C) = 0 := by
    rw [← mTU]
    apply nonpos_iff_eq_zero.mp
    calc
      _ ≤ Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes T.upperRegulator ω
          {s : ℝ | 0 ≤ s ∧ T.workload s.toNNReal ω < capacity} :=
        measure_mono (by
          intro s (hs : s ∈ J ∩ C)
          exact ⟨hs.1.1.le, by rw [← hY, show S.workload s.toNNReal ω = 0 from hs.2]; exact hc⟩)
      _ = 0 := T.upperPostContact ω hT
  have hm := congrArg (fun f : StieltjesFunction ℝ => f.measure (J ∩ C)) hsum
  simp only [StieltjesFunction.measure_add, Measure.coe_add, Pi.add_apply, h0S, h0T,
    add_zero] at hm
  rw [eval_measure_inter_of_subset_union_null SL.measure J C E hE_S hsub,
    eval_measure_inter_of_subset_union_null TL.measure J C E hE_T hsub] at hm
  change SL.measure (Ioc 0 (t : ℝ)) = TL.measure (Ioc 0 (t : ℝ)) at hm
  rw [SL.measure_Ioc, TL.measure_Ioc, hSL, hTL] at hm
  have hlo : S.lowerRegulator t ω = T.lowerRegulator t ω := by
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, hSL0, hTL0, sub_zero] at hm
    have hnonS : 0 ≤ S.lowerRegulator t ω := by
      simpa only [hSL0] using S.lowerMonotone ω hS 0 t zero_le
    have hnonT : 0 ≤ T.lowerRegulator t ω := by
      simpa only [hTL0] using T.lowerMonotone ω hT 0 t zero_le
    exact (ENNReal.ofReal_eq_ofReal_iff hnonS hnonT).mp hm
  refine ⟨hlo, ?_⟩
  have hh := hY t
  rw [S.balance _ ω hS, T.balance _ ω hT, hlo] at hh
  linarith
