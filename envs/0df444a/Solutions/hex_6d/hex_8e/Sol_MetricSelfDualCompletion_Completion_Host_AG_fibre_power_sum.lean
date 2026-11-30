-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.fibre_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:26:19.12936+00:00
-- url     : https://prove2.me/submissions/3f906826-4112-4980-a499-b8e14a43712a

import Mathlib
namespace PSFibre
open Finset
theorem S_lt (L : Type) [Field L] [Fintype L] (i : ℕ) (h : i < Fintype.card L - 1) :
    ∑ x : L, x ^ i = 0 := FiniteField.sum_pow_lt_card_sub_one (K := L) i h
theorem S_top (L : Type) [Field L] [Fintype L] :
    ∑ x : L, x ^ (Fintype.card L - 1) = -1 := by
  classical
  have h1 : ∀ x : L, x ^ (Fintype.card L - 1) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · subst hx
      apply zero_pow
      have : 1 < Fintype.card L := Fintype.one_lt_card
      omega
    · exact FiniteField.pow_card_sub_one_eq_one x hx
  simp_rw [h1]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (Finset.univ.filter (fun x : L => ¬ x = 0)).card = Fintype.card L - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : L), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [hc, Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero]
  simp
theorem F_le (L K : Type) [Field L] [Fintype L] [Field K] [Algebra L K] (y : K) (m : ℕ)
    (hm : m ≤ Fintype.card L - 1) :
    ∑ β : L, (y + algebraMap L K β) ^ m = algebraMap L K (∑ β : L, β ^ m) := by
  simp_rw [add_comm y, add_pow]
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ range (m + 1), ∑ β : L, algebraMap L K β ^ i * y ^ (m - i) * (m.choose i : K)
      = algebraMap L K (∑ β : L, β ^ i) * (y ^ (m - i) * (m.choose i : K)) := by
    intro i _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [map_pow, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [S_lt L i (by omega), map_zero, zero_mul]
theorem main (s : ℕ) (L K : Type) [Field L] [Fintype L] [Field K] [CharP K 2]
    [Algebra L K] (hL : Fintype.card L = 2 ^ s) (hs : 1 ≤ s) (y : K) (k : ℕ)
    (hk : k ≤ 2 * 2 ^ s - 2) :
    ∑ β : L, (y + algebraMap L K β) ^ k =
      if k = 2 ^ s - 1 ∨ k = 2 * 2 ^ s - 2 then 1 else 0 := by
  have hq2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  by_cases hkq : k ≤ 2 ^ s - 1
  · rw [F_le L K y k (by omega)]
    rcases Nat.lt_or_ge k (2 ^ s - 1) with hlt | hge
    · rw [S_lt L k (by omega), map_zero, if_neg (by omega)]
    · have hk' : k = Fintype.card L - 1 := by omega
      rw [hk', S_top, map_neg, map_one, CharTwo.neg_eq, if_pos (by omega)]
  · obtain ⟨r, rfl⟩ : ∃ r, k = 2 ^ s + r := ⟨k - 2 ^ s, by omega⟩
    have hfrob : ∀ β : L, (y + algebraMap L K β) ^ (2 ^ s) = y ^ (2 ^ s) + algebraMap L K β := by
      intro β
      rw [add_pow_char_pow, ← map_pow, ← hL, FiniteField.pow_card]
    have hsplit : ∀ β : L, (y + algebraMap L K β) ^ (2 ^ s + r) =
        y ^ (2 ^ s) * (y + algebraMap L K β) ^ r + (y + algebraMap L K β) ^ (r + 1)
          - y * (y + algebraMap L K β) ^ r := by
      intro β
      rw [pow_add, hfrob, pow_succ]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      F_le L K y r (by omega), F_le L K y (r + 1) (by omega), S_lt L r (by omega), map_zero,
      mul_zero, mul_zero, zero_add, sub_zero]
    rcases Nat.lt_or_ge (r + 1) (2 ^ s - 1) with hlt | hge
    · rw [S_lt L (r + 1) (by omega), map_zero, if_neg (by omega)]
    · have hk' : r + 1 = Fintype.card L - 1 := by omega
      rw [hk', S_top, map_neg, map_one, CharTwo.neg_eq, if_pos (by omega)]
end PSFibre
theorem solution (s : ℕ) (L K : Type) [Field L] [Fintype L] [Field K] [CharP K 2]
    [Algebra L K] (hL : Fintype.card L = 2 ^ s) (hs : 1 ≤ s) (y : K) (k : ℕ)
    (hk : k ≤ 2 * 2 ^ s - 2) :
    ∑ β : L, (y + algebraMap L K β) ^ k =
      if k = 2 ^ s - 1 ∨ k = 2 * 2 ^ s - 2 then 1 else 0 :=
  PSFibre.main s L K hL hs y k hk
