-- Prove2me | solution 1 for GoodHypotheses.Proper.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:26:18.163475+00:00
-- url     : https://prove2.me/submissions/c6c92903-ccfd-4462-bd4c-4824b73a98e6

import Mathlib
import Definitions.hex_86.hex_9a.Def_GoodHypotheses_Proper_Proxies

open GoodHypotheses.Proper

namespace GoodHypotheses.Proper.QuantileAux

/-- If some index qualifies, `wQuantile` is the value of a qualifying index that is minimal
among qualifying values. -/
theorem wQuantile_spec {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i) :
    ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i ∧ wQuantile v w lam = v j ∧
      ∀ k, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v k), w i →
        wQuantile v w lam ≤ v k := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hS : ((Finset.univ.filter fun j =>
      lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i).image v).Nonempty :=
    ⟨v j₀, Finset.mem_image.2 ⟨j₀, by simpa using hj₀, rfl⟩⟩
  have hq : wQuantile v w lam = _ := dif_pos hS
  obtain ⟨j, hjmem, hjv⟩ := Finset.mem_image.1 (Finset.min'_mem _ hS)
  refine ⟨j, (Finset.mem_filter.1 hjmem).2, by rw [hq, hjv], fun k hk => ?_⟩
  rw [hq]
  exact Finset.min'_le _ _ (Finset.mem_image.2 ⟨k, by simpa using hk, rfl⟩)

/-- With nonnegative weights summing to `1` and `lam ≤ 1`, some index qualifies
(one with the largest value has cumulative weight `1`). -/
theorem exists_qualifying {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ)
    (hw1 : ∑ i, w i = 1) (hlam1 : lam ≤ 1) :
    ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hw1
    norm_num at hw1
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ v hne
  refine ⟨j, ?_⟩
  rw [Finset.filter_true_of_mem (fun i _ => hj i (Finset.mem_univ i)), hw1]
  exact hlam1

/-- If some index qualifies and some value lies strictly below the quantile, then the total
weight strictly below the quantile is `< lam` (else the largest such value would qualify). -/
theorem sum_below_lt_of_nonempty {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i)
    (hT : (Finset.univ.filter fun i => v i < wQuantile v w lam).Nonempty) :
    ∑ i ∈ Finset.univ.filter (fun i => v i < wQuantile v w lam), w i < lam := by
  obtain ⟨-, -, -, hmin⟩ := wQuantile_spec v w lam hne
  obtain ⟨k, hkT, hk⟩ := Finset.exists_max_image _ v hT
  by_contra H
  rw [not_lt] at H
  have hsub : Finset.univ.filter (fun i => v i < wQuantile v w lam) ⊆
      Finset.univ.filter (fun i => v i ≤ v k) := fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hk i hi⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
  have := hmin k (H.trans hle)
  exact absurd (Finset.mem_filter.1 hkT).2 (not_lt.2 this)

/-- For `0 < lam`, the total weight strictly below the quantile is `< lam`. -/
theorem sum_below_lt {n : ℕ} (v w : Fin n → ℝ) (lam : ℝ) (hw : ∀ i, 0 ≤ w i) (hlam : 0 < lam)
    (hne : ∃ j, lam ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ≤ v j), w i) :
    ∑ i ∈ Finset.univ.filter (fun i => v i < wQuantile v w lam), w i < lam := by
  by_cases hT : (Finset.univ.filter fun i => v i < wQuantile v w lam).Nonempty
  · exact sum_below_lt_of_nonempty v w lam hw hne hT
  · rw [Finset.not_nonempty_iff_eq_empty.1 hT, Finset.sum_empty]; exact hlam

end GoodHypotheses.Proper.QuantileAux

open GoodHypotheses.Proper.QuantileAux in
theorem solution {X : Type*} {n : ℕ} (h : Fin n → X → ℝ) (W : Fin n → ℝ)
    (hW0 : ∀ i, 0 ≤ W i) (hW1 : ∑ i, W i = 1) :
    (∀ x, weightAbove h W x ≤ 1 / 2 ∧ weightBelow h W x < 1 / 2 ∧ 0 < weightTie h W x) ∧
      (∀ i, IsScheffe (h i) (medianProxy h W) (medianScheffe h W i)) ∧
      (∀ x, ∑ i, W i * medianScheffe h W i x = 1 / 2) ∧
      (∀ (ν : X → ℝ) (x y : X),
        ∑ i, W i * empiricalLoss (medianScheffe h W i) (medianProxy h W) ν x y = 0) := by
  classical
  -- below + tie + above = 1, below < 1/2, below + tie ≥ 1/2
  have key : ∀ x, weightBelow h W x < 1 / 2 ∧ 1 / 2 ≤ weightBelow h W x + weightTie h W x ∧
      weightBelow h W x + weightTie h W x + weightAbove h W x = 1 ∧ 0 ≤ weightBelow h W x := by
    intro x
    have hρ : medianProxy h W x = wQuantile (fun i => h i x) W (1 / 2) := rfl
    have hne := exists_qualifying (fun i => h i x) W (1 / 2) hW1 (by norm_num)
    obtain ⟨j, hj, hρj, -⟩ := wQuantile_spec (fun i => h i x) W (1 / 2) hne
    have hb := sum_below_lt (fun i => h i x) W (1 / 2) hW0 (by norm_num) hne
    unfold weightBelow weightTie weightAbove
    rw [hρ]
    generalize wQuantile (fun i => h i x) W (1 / 2) = q at hρj hb ⊢
    subst hρj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_filter]; exact hb
    · rw [← Finset.sum_add_distrib]
      refine hj.trans (le_of_eq ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (h i x) (h j x) with hl | he | hg
      · simp [hl, hl.le, hl.ne]
      · simp [he]
      · simp [not_le.2 hg, not_lt.2 hg.le, hg.ne']
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← hW1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (h i x) (h j x) with hl | he | hg
      · simp [hl, hl.ne, not_lt.2 hl.le]
      · simp [he]
      · simp [not_lt.2 hg.le, hg.ne', hg]
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hW0 i]
  have part1 : ∀ x, weightAbove h W x ≤ 1 / 2 ∧ weightBelow h W x < 1 / 2 ∧
      0 < weightTie h W x := by
    intro x
    obtain ⟨h1, h2, h3, -⟩ := key x
    exact ⟨by linarith, h1, by linarith⟩
  have hsum : ∀ x, ∑ i, W i * medianScheffe h W i x = 1 / 2 := by
    intro x
    have htie := (part1 x).2.2
    have : ∀ i, W i * medianScheffe h W i x =
        (if medianProxy h W x < h i x then W i else 0) +
          (1 / 2 - weightAbove h W x) / weightTie h W x *
            (if h i x = medianProxy h W x then W i else 0) := by
      intro i
      unfold medianScheffe
      rcases lt_trichotomy (h i x) (medianProxy h W x) with hl | he | hg
      · simp [hl, hl.ne, not_lt.2 hl.le]
      · simp [he]; ring
      · simp [hg, hg.ne']
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.mul_sum]
    change weightAbove h W x + _ * weightTie h W x = 1 / 2
    field_simp
    ring
  refine ⟨part1, ?_, hsum, ?_⟩
  · intro i x
    obtain ⟨h1, h2, h3, h4⟩ := key x
    have htie := (part1 x).2.2
    unfold medianScheffe
    refine ⟨?_, ?_, fun hg => if_pos hg, fun hl => ?_⟩
    · split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (by linarith) htie.le
    · split_ifs
      · norm_num
      · norm_num
      · rw [div_le_one htie]; linarith
    · rw [if_neg (not_lt.2 hl.le), if_pos hl]
  · intro ν x y
    have : ∀ i, W i * empiricalLoss (medianScheffe h W i) (medianProxy h W) ν x y =
        -(W i * medianScheffe h W i y) +
          medianProxy h W x / ν x * (W i * medianScheffe h W i x) +
          (1 - medianProxy h W x / ν x) / 2 * W i := by
      intro i; unfold empiricalLoss; ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum, hW1]
    ring
