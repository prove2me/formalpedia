-- Prove2me | solution 1 for FoundationsML.MultiClass.ovo_ova_testing_cost_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:35:13.832153+00:00
-- url     : https://prove2.me/submissions/2a7e677e-90d0-4c8b-9a27-a048928a8eb7

import Mathlib

theorem solution (k : ℕ) (hk : 2 ≤ k) (ct : ℝ) (hct : 0 < ct) :
    ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) * ct =
      (((k : ℝ) - 1) / 2) * ((k : ℝ) * ct) ∧
    ((Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card : ℝ) * ct ≠
      ((k : ℝ) - 1) * ((k : ℝ) * ct) := by
  have hcard : (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card = k.choose 2 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have h1 : ∀ a : Fin k, (∑ b : Fin k, if a < b then 1 else 0) = k - 1 - (a : ℕ) := by
      intro a
      rw [← Finset.card_filter, ← Fin.card_Ioi]
      congr 1
      ext b; simp
    simp only [h1]
    rw [Fin.sum_univ_eq_sum_range (fun a => k - 1 - a) k, Nat.choose_two_right]
    have h2 : ∑ a ∈ Finset.range k, (k - 1 - a) = ∑ a ∈ Finset.range k, a := by
      have := Finset.sum_range_reflect (fun a => a) k
      simpa using this
    rw [h2, ← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ (by norm_num)]
  have hch : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  rw [hcard, hch]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by ring, fun h => ?_⟩
  have : (k : ℝ) * ((k : ℝ) - 1) * ct * (1 / 2 - 1) = 0 := by linarith
  have hpos : 0 < (k : ℝ) * ((k : ℝ) - 1) * ct := by
    apply mul_pos (mul_pos (by linarith) (by linarith)) hct
  nlinarith
