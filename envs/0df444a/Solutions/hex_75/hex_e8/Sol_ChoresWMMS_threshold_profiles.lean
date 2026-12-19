-- Prove2me | solution 1 for ChoresWMMS.threshold_profiles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:53:28.354161+00:00
-- url     : https://prove2.me/submissions/5f0c94f6-eba2-42b9-ba27-ff19f325e7a4

import Mathlib

open Finset MeasureTheory

namespace TPR

theorem single_tail (a w : ℝ) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi (0 : ℝ), (if t < a then w else 0) = a * w := by
  have h1 : (fun t : ℝ => if t < a then w else 0) = (Set.Iio a).indicator (fun _ => w) := by
    funext t; simp [Set.indicator, Set.mem_Iio]
  rw [h1, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, setIntegral_const,
    Real.volume_real_Ioo, sub_zero, max_eq_left ha, smul_eq_mul]

theorem single_tail_integrable (a w : ℝ) :
    IntegrableOn (fun t : ℝ => if t < a then w else 0) (Set.Ioi 0) := by
  have h1 : (fun t : ℝ => if t < a then w else 0) = (Set.Iio a).indicator (fun _ => w) := by
    funext t; simp [Set.indicator, Set.mem_Iio]
  rw [h1, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

end TPR

open TPR

theorem solution {N : Type} [Fintype N] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (ω R : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (hR : ∀ t, R t = ∑ i ∈ univ.filter (fun i => t < lam i), w i) :
    Monotone ω ∧ Antitone R ∧
      (∀ t, ∑ i ∈ univ.filter (fun i => ω t < w i), w i ≤ R t) ∧
      ∫ t in Set.Ioi (0 : ℝ), R t = ∑ i, lam i * w i := by
  have hω0 : ∀ t, 0 ≤ ω t := by
    intro t; rw [hω t]; split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact le_trans (le_of_lt (hw i)) (le_sup' w hi)
    · exact le_refl 0
  have hle : ∀ t i, lam i ≤ t → w i ≤ ω t := by
    intro t i hi
    have hmem : i ∈ univ.filter fun i => lam i ≤ t := by simp [hi]
    rw [hω t, dif_pos ⟨i, hmem⟩]
    exact le_sup' w hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hst
    by_cases hs : (univ.filter fun i => lam i ≤ s).Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hsub : (univ.filter fun i => lam i ≤ s) ⊆ (univ.filter fun i => lam i ≤ t) := by
        intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; linarith
      rw [hω s, dif_pos ⟨i, hi⟩]
      apply sup'_le
      intro j hj
      exact hle t j (by simp only [mem_filter, mem_univ, true_and] at hj; linarith)
    · rw [hω s, dif_neg hs]; exact hω0 t
  · intro s t hst
    rw [hR s, hR t]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; linarith
    · intro j _ _; exact le_of_lt (hw j)
  · intro t
    rw [hR t]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hc; push Not at hc
      have := hle t j hc; linarith
    · intro j _ _; exact le_of_lt (hw j)
  · have hR' : ∀ t, R t = ∑ i, (if t < lam i then w i else 0) := by
      intro t; rw [hR t, sum_filter]
    simp_rw [hR']
    rw [integral_finset_sum _ (fun i _ => single_tail_integrable (lam i) (w i))]
    apply sum_congr rfl
    intro i _
    exact single_tail (lam i) (w i) (hlam i)
