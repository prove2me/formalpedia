-- Prove2me | solution 1 for InterdepSOS.KHL.display_6_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:09.459621+00:00
-- url     : https://prove2.me/submissions/227c5669-c4a4-43fa-8bb3-796686657203

import Mathlib
import Definitions.hex_d1.hex_6a.Def_InterdepSOS_KHL_Setting

open InterdepSOS.KHL

theorem solution {n m : ℕ} (k : ℕ) (v : Valuation n m)
    (hv : IsCombValuation k v) (hsos : ∀ i T, IsSOS k (v i T))
    (s : Signal n) (hs : InGrid k s) (T : Allocation n m) :
    welfare v T s ≤ other v T s +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
          (v i (T i) (Function.update (0 : Signal n) i (s i)) - v i (T i) (0 : Signal n)) ∧
      other v T s +
          ∑ i ∈ Finset.univ.filter (fun i => 0 < s i),
            (v i (T i) (Function.update (0 : Signal n) i (s i)) - v i (T i) (0 : Signal n)) ≤
        other v T s + self k v T s := by
  have hz : InGrid k (0 : Signal n) := fun i => lt_of_le_of_lt (Nat.zero_le _) (hs i)
  constructor
  · rw [welfare, other, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : 0 < s i
    · rw [if_pos hi, add_comm, ← sub_le_iff_le_add]
      have h := hsos i (T i) i 0 (s i) s 0 hs hz (by simpa using hs i)
        (fun j _ => Nat.zero_le (s j))
      have hu : Function.update (0 : Signal n) i 0 = 0 := Function.update_eq_self i 0
      rw [Nat.zero_add, Function.update_eq_self, hu] at h
      exact h
    · have hu : Function.update s i 0 = s :=
        Function.update_eq_self_iff.mpr (Nat.eq_zero_of_not_pos hi).symm
      rw [if_neg hi, add_zero, hu]
  · have hlevel (i : Fin n) : s i ∈ Finset.Icc 1 (k - 1) ↔ 0 < s i := by
      rw [Finset.mem_Icc]
      have := hs i
      omega
    rw [self, Finset.sum_fiberwise_eq_sum_filter]
    simp_rw [hlevel]
    exact add_le_add_right (Finset.sum_le_sum fun i _ =>
      sub_le_self _ (hv.1 i (T i) 0 hz)) _
