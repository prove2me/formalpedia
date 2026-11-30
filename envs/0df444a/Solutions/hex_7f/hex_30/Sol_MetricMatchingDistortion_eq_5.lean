-- Prove2me | solution 1 for MetricMatchingDistortion.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:35:06.297449+00:00
-- url     : https://prove2.me/submissions/8ac60167-d14c-48c6-a5f1-a8f171923859

import Theorems.hex_81.hex_05.Thm_MetricMatchingDistortion_lemma_3_2
import Theorems.hex_d3.hex_20.Thm_MetricMatchingDistortion_ps_mass
import Theorems.hex_3a.hex_03.Thm_MetricMatchingDistortion_corollary_6_6
import Definitions.hex_db.hex_02.Def_MetricMatchingDistortion_IsClusterCompletion

open MetricMatchingDistortion

namespace MMDEq5

lemma pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
  have h : ∑ a, μ a = 1 := by rw [← tsum_fintype (L := .unconditional _)]; exact PMF.tsum_coe μ
  rw [h, ENNReal.toReal_one]

end MMDEq5

open MMDEq5 in
theorem solution (n : ℕ) [NeZero n] (rk : Ranking n) (rule : SelectionRule n)
    (hrule : IsSelectionRule rk rule)
    (complete : (Fin n → Fin n → ℝ) → (Fin n ⊕ Fin n → Fin n) → (Fin n → Fin n → ℝ))
    (hcomplete : IsClusterCompletion complete) (k : ℝ) (hk0 : 0 < k) (hkn : k ≤ n)
    (d : Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ) (hd : IsConsistentPseudometric rk d)
    (πstar : Equiv.Perm (Fin n)) :
    ∑ c, (randRepPartition rk rule c).toReal * fracCost (complete (psAlloc rk (1 - k / n)) c) d ≤
      ((n - k) / k + 2 * k * (n : ℝ) ^ theta) * matchingCost πstar d := by
  set N : ℝ := (n : ℝ) with hNdef
  have hN0 : 0 < N := by rw [hNdef]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set μ := randRepPartition rk rule with hμ
  set X := psAlloc rk (1 - k / N) with hX
  have hkN : k / N ≤ 1 := (div_le_one hN0).2 hkn
  have hkN0 : 0 < k / N := div_pos hk0 hN0
  have hpm := (ps_mass n rk)
  have hXp : IsPartialFractionalMatching X := (hpm.1 (1 - k / N) (by linarith) (by linarith)).1
  have hmass : unmatchedMass X = k := hpm.2 k hk0 hkn
  have hdnn : ∀ a b, 0 ≤ d (Sum.inl a) (Sum.inr b) := fun a b => hd.1.1 _ _
  have h32 := lemma_3_2 n rk rule hrule
  have hW := h32.2 d hd πstar
  have hcor := (corollary_6_6 n rk d hd πstar (1 - k / N) (by linarith) (by linarith)).1
  have hratio : (1 - k / N) / (1 - (1 - k / N)) = (N - k) / k := by
    rw [sub_sub_cancel]; field_simp
  rw [hratio] at hcor
  -- pointwise bound
  have hpt : ∀ c, (μ c).toReal * fracCost (complete X c) d ≤
      (μ c).toReal * (fracCost X d + k * partitionCost c d) := by
    intro c
    by_cases hc : μ c = 0
    · simp [hc]
    · have hsupp : c ∈ μ.support := (PMF.mem_support_iff _ _).2 hc
      have hcc := (hcomplete X c hXp (h32.1 c hsupp)).2 d hdnn
      rw [hmass] at hcc
      exact mul_le_mul_of_nonneg_left (by linarith [hcc.1, hcc.2]) ENNReal.toReal_nonneg
  calc ∑ c, (μ c).toReal * fracCost (complete X c) d
      ≤ ∑ c, (μ c).toReal * (fracCost X d + k * partitionCost c d) := Finset.sum_le_sum fun c _ => hpt c
    _ = fracCost X d + k * ∑ c, (μ c).toReal * partitionCost c d := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal, one_mul,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun c _ => by ring
    _ ≤ (N - k) / k * matchingCost πstar d + k * (2 * N ^ theta * matchingCost πstar d) := by
        gcongr
    _ = ((N - k) / k + 2 * k * N ^ theta) * matchingCost πstar d := by ring
