-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_weights
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T20:36:04.722063+00:00
-- url     : https://prove2.me/submissions/0541bec8-6845-47e0-bff9-79e265fed885

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ a : ℕ → ℝ,
    (∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * a (k + i)) →
    ∀ n : ℕ, (∀ k : ℕ, k ≤ n →
        0 ≤ (n.choose k : ℝ) * ∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) ∧
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) = a 0 := by
  intro a ha n
  refine ⟨fun k _ => mul_nonneg (Nat.cast_nonneg _) (ha (n - k) k), ?_⟩
  -- The summand of the expanded double sum.
  set F : ℕ → ℕ → ℝ := fun k i =>
    (n.choose k : ℝ) * ((-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i)) with hF
  -- Alternating binomial identity: ∑ k, C(j,k) (-1)^(j-k) = 0^j.
  have key : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)
      = (0 : ℝ) ^ j := by
    intro j
    have h := add_pow (-1 : ℝ) 1 j
    rw [neg_add_cancel] at h
    -- h : (0:ℝ)^j = ∑ m ∈ range (j+1), (-1)^m * 1^(j-m) * (j.choose m)
    have h2 : (0 : ℝ) ^ j = ∑ m ∈ Finset.range (j + 1), (j.choose m : ℝ) * (-1 : ℝ) ^ m := by
      rw [h]
      apply Finset.sum_congr rfl
      intro m _
      rw [one_pow]; ring
    have hrefl : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)
        = ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (-1 : ℝ) ^ k := by
      rw [← Finset.sum_range_reflect (fun k => (j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) (j + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      show (j.choose (j + 1 - 1 - k) : ℝ) * (-1 : ℝ) ^ (j - (j + 1 - 1 - k)) = _
      rw [show j + 1 - 1 - k = j - k by omega, Nat.sub_sub_self hkj, Nat.choose_symm hkj]
    rw [hrefl, h2]
  -- Step 1: expand the outer factor into the inner sums.
  have step1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        (∑ i ∈ Finset.range (n - k + 1), (-1 : ℝ) ^ i * ((n - k).choose i : ℝ) * a (k + i))
      = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
  rw [step1]
  -- Step 2: pass to the rectangle range(n+1) × range(n+1); extra terms vanish.
  have step2 : ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i
      = ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p.1 p.2 := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    intro i hi hi'
    have hi1 : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi2 : n - k < i := by
      simp only [Finset.mem_range] at hi'
      omega
    have : (n - k).choose i = 0 := Nat.choose_eq_zero_of_lt hi2
    simp [hF, this]
  rw [step2]
  -- Step 3: fiberwise over j = p.1 + p.2 ∈ range (2n+1).
  have step3 : ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), F p.1 p.2
      = ∑ j ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_range]
    omega
  rw [step3]
  -- Step 4: fibers with j > n vanish (choose factor is zero there).
  have step4 : ∑ j ∈ Finset.range (2 * n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2
      = ∑ j ∈ Finset.range (n + 1),
          ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2 := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    intro j hj hj'
    have hj1 : j ≤ 2 * n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hj2 : n < j := by
      simp only [Finset.mem_range] at hj'
      omega
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨hk1, hi1⟩, hsum⟩ := hp
    have hkn : p.1 ≤ n := Nat.lt_succ_iff.1 hk1
    have hgt : n - p.1 < p.2 := by omega
    have : (n - p.1).choose p.2 = 0 := Nat.choose_eq_zero_of_lt hgt
    simp [hF, this]
  rw [step4]
  -- Step 5: each fiber is a sum over k ∈ range (j+1) of F k (j - k).
  have step5 : ∀ j ∈ Finset.range (n + 1),
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
            (fun p => p.1 + p.2 = j), F p.1 p.2
      = ∑ k ∈ Finset.range (j + 1), F k (j - k) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    apply Finset.sum_nbij' (fun p => p.1) (fun k => (k, j - k))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hk1, hi1⟩, hsum⟩ := hp
      exact Finset.mem_range.2 (by omega)
    · intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · show k ∈ Finset.range (n + 1)
        exact Finset.mem_range.2 (by omega)
      · show j - k ∈ Finset.range (n + 1)
        exact Finset.mem_range.2 (by omega)
      · show k + (j - k) = j
        omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hk1, hi1⟩, hsum⟩ := hp
      exact Prod.ext_iff.2 ⟨rfl, by
        show j - p.1 = p.2
        omega⟩
    · intro k hk
      rfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hk1, hi1⟩, hsum⟩ := hp
      have : p.2 = j - p.1 := by omega
      rw [this]
  rw [Finset.sum_congr rfl step5]
  -- Step 6: evaluate each fiber sum: a j * C(n,j) * 0^j.
  have step6 : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (j + 1), F k (j - k) = a j * (n.choose j : ℝ) * (0 : ℝ) ^ j := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hterm : ∀ k ∈ Finset.range (j + 1),
        F k (j - k) = (a j * (n.choose j : ℝ)) * ((j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hcm : (n.choose k) * ((n - k).choose (j - k)) = (n.choose j) * (j.choose k) := by
        have h := Nat.choose_mul (n := n) (k := j) (s := k) hkj
        exact h.symm
      have hsum : k + (j - k) = j := Nat.add_sub_cancel' hkj
      simp only [hF]
      rw [hsum]
      have hcast : ((n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ)) = ((n.choose j : ℝ) * (j.choose k : ℝ)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hcm]
      calc (n.choose k : ℝ) * ((-1 : ℝ) ^ (j - k) * ((n - k).choose (j - k) : ℝ) * a j)
          = ((n.choose k : ℝ) * ((n - k).choose (j - k) : ℝ)) * ((-1 : ℝ) ^ (j - k) * a j) := by ring
        _ = ((n.choose j : ℝ) * (j.choose k : ℝ)) * ((-1 : ℝ) ^ (j - k) * a j) := by rw [hcast]
        _ = (a j * (n.choose j : ℝ)) * ((j.choose k : ℝ) * (-1 : ℝ) ^ (j - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, key]
  rw [Finset.sum_congr rfl step6]
  -- Step 7: only the j = 0 term survives.
  have hsingle : ∑ j ∈ Finset.range (n + 1), a j * (n.choose j : ℝ) * (0 : ℝ) ^ j
      = a 0 * (n.choose 0 : ℝ) * (0 : ℝ) ^ 0 := by
    apply Finset.sum_eq_single 0
    · intro j _ hj0
      rw [zero_pow (Nat.pos_of_ne_zero hj0).ne']
      ring
    · simp
  rw [hsingle]
  simp

