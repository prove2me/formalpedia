-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.post_contact_jump_clipping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:13:36.928785+00:00
-- url     : https://prove2.me/submissions/5103ef30-61ac-4664-8e53-fbe31d80bfac

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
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

private theorem regulatorAtom {Ω : Type} (R : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => R t ω))
    (hr : ∀ t, ContinuousWithinAt (fun s => R s ω) (Ici t) t) (t : ℝ≥0) :
    Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes R ω {(t : ℝ)} =
      ENNReal.ofReal (R t ω - leftLim (fun u : ℝ => R u.toNNReal ω) (t : ℝ)) := by
  obtain ⟨f, hf, hμ⟩ := regulatorStieltjes_eq_stieltjes R ω hm hr
  rw [hμ, f.measure_singleton, hf]
  simp only [Real.toNNReal_coe]

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ)
    (S : Kyprianou.Ch08.StorageV2.MinimalCappedStorage P input initial capacity)
    (ω : Ω) (hω : ω ∈ S.good) (t : ℝ≥0) :
    S.workload t ω = max 0 (min capacity
      (initial + input t ω +
        leftLim (fun u : ℝ => S.lowerRegulator u.toNNReal ω) (t : ℝ) -
        leftLim (fun u : ℝ => S.upperRegulator u.toNNReal ω) (t : ℝ))) := by
  rcases S.regulatorWorkloadCadlag ω hω with ⟨_, hlc, huc⟩
  have hlm : Monotone (fun s => S.lowerRegulator s ω) := fun a b hab =>
    S.lowerMonotone ω hω a b hab
  have hum : Monotone (fun s => S.upperRegulator s ω) := fun a b hab =>
    S.upperMonotone ω hω a b hab
  let l := leftLim (fun u : ℝ => S.lowerRegulator u.toNNReal ω) (t : ℝ)
  let u := leftLim (fun u : ℝ => S.upperRegulator u.toNNReal ω) (t : ℝ)
  have hl : l ≤ S.lowerRegulator t ω := by
    have hm : Monotone (fun s : ℝ => S.lowerRegulator s.toNNReal ω) :=
      fun _ _ hab => hlm (Real.toNNReal_mono hab)
    simpa [l] using hm.leftLim_le (x := (t : ℝ)) (y := (t : ℝ)) le_rfl
  have hu : u ≤ S.upperRegulator t ω := by
    have hm : Monotone (fun s : ℝ => S.upperRegulator s.toNNReal ω) :=
      fun _ _ hab => hum (Real.toNNReal_mono hab)
    simpa [u] using hm.leftLim_le (x := (t : ℝ)) (y := (t : ℝ)) le_rfl
  have hL (hy : 0 < S.workload t ω) : S.lowerRegulator t ω = l := by
    have hsub : ({(t : ℝ)} : Set ℝ) ⊆
        {s : ℝ | 0 ≤ s ∧ 0 < S.workload s.toNNReal ω} := by
      simp [hy]
    have hm := measure_mono (μ := Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes
      S.lowerRegulator ω) hsub
    rw [S.lowerPostContact ω hω, regulatorAtom _ _ hlm (fun s => (hlc s).1)] at hm
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hm))) hl
  have hU (hy : S.workload t ω < capacity) : S.upperRegulator t ω = u := by
    have hsub : ({(t : ℝ)} : Set ℝ) ⊆
        {s : ℝ | 0 ≤ s ∧ S.workload s.toNNReal ω < capacity} := by
      simp [hy]
    have hm := measure_mono (μ := Kyprianou.Ch08.StorageV2.storageRegulatorStieltjes
      S.upperRegulator ω) hsub
    rw [S.upperPostContact ω hω, regulatorAtom _ _ hum (fun s => (huc s).1)] at hm
    exact le_antisymm (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hm))) hu
  rcases S.range t ω hω with ⟨hy0, hyc⟩
  have hb := S.balance t ω hω
  change S.workload t ω = max 0 (min capacity (initial + input t ω + l - u))
  rcases eq_or_lt_of_le hy0 with he | hp
  · by_cases hc : capacity = 0
    · rw [← he, hc, max_eq_left (min_le_left _ _)]
    · have hup := hU (lt_of_le_of_ne hyc (by simpa [← he] using Ne.symm hc))
      have hraw : initial + input t ω + l - u ≤ 0 := by linarith
      rw [← he, max_eq_left ((min_le_right _ _).trans hraw)]
  · rcases eq_or_lt_of_le hyc with he | hp'
    · have hlo := hL hp
      have hraw : capacity ≤ initial + input t ω + l - u := by linarith
      rw [he, min_eq_left hraw, max_eq_right (hy0.trans hyc)]
    · have hlo := hL hp
      have hup := hU hp'
      have hraw : initial + input t ω + l - u = S.workload t ω := by linarith
      rw [hraw, min_eq_right hyc, max_eq_right hy0]
