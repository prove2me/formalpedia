-- Prove2me | solution 1 for ChoresWMMS.y_increment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:42.098418+00:00
-- url     : https://prove2.me/submissions/e18b7d9b-a5c0-48f8-ae71-4d665fad2ebe

import Theorems.hex_55.hex_67.Thm_ChoresWMMS_exit_cost_exact

open ChoresWMMS Finset

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (S : Finset (Fin n))
    (hS : ∀ a ∈ S, ∃ h ≤ m, 3 * I.w a ≤ I.cost a (bundleAfter own h a)) (d : ℕ) :
    socialCost I own m S = 3 * ∑ a ∈ S, I.w a ∧
    3 * ∑ a ∈ S, I.w a - socialCost I own d S = socialCost I own m S - socialCost I own d S ∧
    0 ≤ 3 * ∑ a ∈ S, I.w a - socialCost I own d S := by
  have hm : socialCost I own m S = 3 * ∑ a ∈ S, I.w a := by
    unfold socialCost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨hle, hcost, hafter⟩ := exit_cost_exact I hI own hrun a (hS a ha)
    rw [hafter m hle, hcost]
  have hmono : socialCost I own d S ≤ socialCost I own m S := by
    unfold socialCost
    refine Finset.sum_le_sum fun a _ => ?_
    unfold Instance.cost
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => hI.1.2 a e
    intro e he
    unfold bundleAfter at he ⊢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨by omega, he.2⟩
  refine ⟨hm, by rw [hm], ?_⟩
  linarith
