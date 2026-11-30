-- Prove2me | solution 1 for SwitchingRegret.Dyadic.sample_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:06:30.654689+00:00
-- url     : https://prove2.me/submissions/f5fe83c9-d58b-4b6a-a431-2a49326a214a

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.Prob
open SwitchingRegret.Dyadic

theorem Prob_sample_eq_iff {K : ℕ} [NeZero K] (p : Vec K) (u : ℝ) (a : Fin K) :
    sample p u = a ↔
      (u ≤ ∑ k ∈ Finset.Iic a, p k ∧ ∀ b < a, ∑ k ∈ Finset.Iic b, p k < u) ∨
      ((∀ b : Fin K, ∑ k ∈ Finset.Iic b, p k < u) ∧ a = ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩) := by
  unfold sample
  simp only
  split_ifs with h
  · have hnot : ¬ ∀ b : Fin K, ∑ k ∈ Finset.Iic b, p k < u := by
      obtain ⟨c, hc⟩ := h
      rw [Finset.mem_filter] at hc
      intro hall
      exact absurd hc.2 (not_le.mpr (hall c))
    constructor
    · intro hm
      left
      subst hm
      have hmem := Finset.min'_mem _ h
      rw [Finset.mem_filter] at hmem
      refine ⟨hmem.2, fun b hb => ?_⟩
      by_contra hcon
      push Not at hcon
      have hb' : b ∈ Finset.univ.filter fun a : Fin K => u ≤ ∑ k ∈ Finset.Iic a, p k := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcon⟩
      exact absurd (Finset.min'_le _ _ hb') (not_le.mpr hb)
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · have ha : a ∈ Finset.univ.filter fun a : Fin K => u ≤ ∑ k ∈ Finset.Iic a, p k := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1⟩
        apply le_antisymm (Finset.min'_le _ _ ha)
        apply Finset.le_min'
        intro b hb
        rw [Finset.mem_filter] at hb
        by_contra hlt
        push Not at hlt
        exact absurd hb.2 (not_le.mpr (h2 b hlt))
      · exact absurd h1 hnot
  · have hall : ∀ b : Fin K, ∑ k ∈ Finset.Iic b, p k < u := by
      intro b
      by_contra hcon
      push Not at hcon
      exact h ⟨b, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hcon⟩⟩
    constructor
    · intro hm; right; exact ⟨hall, hm.symm⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd h1 (not_le.mpr (hall a))
      · exact h2.symm

theorem Prob_sample_measurable {K : ℕ} [NeZero K] :
    Measurable (fun z : Vec K × ℝ => sample z.1 z.2) := by
  apply measurable_to_countable'
  intro a
  have hcum : ∀ b : Fin K, Measurable (fun z : Vec K × ℝ => ∑ k ∈ Finset.Iic b, z.1 k) := by
    intro b
    exact Finset.measurable_sum _ (fun k _ => (measurable_pi_apply k).comp measurable_fst)
  have : (fun z : Vec K × ℝ => sample z.1 z.2) ⁻¹' {a} =
      ({z | z.2 ≤ ∑ k ∈ Finset.Iic a, z.1 k} ∩ ⋂ b : Fin K, ⋂ (_ : b < a),
          {z : Vec K × ℝ | ∑ k ∈ Finset.Iic b, z.1 k < z.2}) ∪
        ((⋂ b : Fin K, {z : Vec K × ℝ | ∑ k ∈ Finset.Iic b, z.1 k < z.2}) ∩
          {_z | a = ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prob_sample_eq_iff, Set.mem_union,
      Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le measurable_snd (hcum a)
  · exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hcum b) measurable_snd
  · exact MeasurableSet.iInter fun b => measurableSet_lt (hcum b) measurable_snd
  · exact MeasurableSet.const _

theorem Prob_sample_law {K : ℕ} [NeZero K] (p : Vec K) (hp : simplex p) (i : Fin K) :
    uniform01 {u | sample p u = i} = ENNReal.ofReal (p i) := by
  set c0 := ∑ k ∈ Finset.Iio i, p k with hc0
  set c1 := ∑ k ∈ Finset.Iic i, p k with hc1
  have hpi : p i = c1 - c0 := by
    rw [hc1, hc0, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self]
    ring
  have hc0nn : 0 ≤ c0 := Finset.sum_nonneg fun k _ => hp.1 k
  have hc1le : c1 ≤ 1 := by
    rw [← hp.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hp.1 k)
  have hc01 : c0 ≤ c1 := by rw [← sub_nonneg, ← hpi]; exact hp.1 i
  have hlast : ∑ k ∈ Finset.Iic (⟨K - 1, by have := NeZero.ne K; omega⟩ : Fin K), p k = 1 := by
    rw [← hp.2]
    congr 1
    ext k
    simp [Fin.le_iff_val_le_val]
    omega
  have key : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (sample p u = i ↔ c0 < u ∧ u ≤ c1) := by
    intro u hu
    rw [Prob_sample_eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · refine ⟨?_, h1⟩
        by_cases hi0 : i.val = 0
        · have : Finset.Iio i = ∅ := by
            ext k; simp [Fin.lt_iff_val_lt_val, hi0]
          rw [hc0, this, Finset.sum_empty]; exact hu.1
        · have hb : (⟨i.val - 1, by omega⟩ : Fin K) < i := by
            rw [Fin.lt_def]; dsimp only; omega
          have := h2 _ hb
          have heq : Finset.Iic (⟨i.val - 1, by omega⟩ : Fin K) = Finset.Iio i := by
            ext k; simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def]; omega
          rw [heq] at this
          exact this
      · exact absurd (h1 _) (by rw [hlast]; exact not_lt.mpr hu.2.le)
    · rintro ⟨h1, h2⟩
      left
      refine ⟨h2, fun b hb => lt_of_le_of_lt ?_ h1⟩
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_Iio]
        exact lt_of_le_of_lt hk hb
      · intro k _ _; exact hp.1 k
  unfold uniform01
  rw [Measure.restrict_apply' measurableSet_Ioo]
  have hset : {u | sample p u = i} ∩ Set.Ioo 0 1 = Set.Ioc c0 c1 ∩ Set.Ioo 0 1 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc]
    constructor
    · rintro ⟨h, hu⟩; exact ⟨(key u hu).mp h, hu⟩
    · rintro ⟨h, hu⟩; exact ⟨(key u hu).mpr h, hu⟩
  rw [hset, hpi]
  apply le_antisymm
  · calc volume (Set.Ioc c0 c1 ∩ Set.Ioo 0 1) ≤ volume (Set.Ioc c0 c1) :=
          measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (c1 - c0) := Real.volume_Ioc
  · calc ENNReal.ofReal (c1 - c0) = volume (Set.Ioo c0 c1) := Real.volume_Ioo.symm
      _ ≤ volume (Set.Ioc c0 c1 ∩ Set.Ioo 0 1) := by
          apply measure_mono
          intro u hu
          refine ⟨⟨hu.1, hu.2.le⟩, lt_of_le_of_lt hc0nn hu.1, lt_of_lt_of_le hu.2 hc1le⟩

end SwitchingRegret.Dyadic.Prob

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.Prob

theorem solution {K : ℕ} [NeZero K] :
    Measurable (fun z : Vec K × ℝ => sample z.1 z.2) ∧
      ∀ p : Vec K, simplex p → ∀ i : Fin K, uniform01 {u | sample p u = i} = ENNReal.ofReal (p i) :=
  ⟨Prob_sample_measurable, fun p hp i => Prob_sample_law p hp i⟩
