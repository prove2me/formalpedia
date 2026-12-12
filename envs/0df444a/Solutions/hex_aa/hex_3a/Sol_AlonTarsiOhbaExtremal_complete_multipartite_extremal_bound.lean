-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.complete_multipartite_extremal_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:48:41.805668+00:00
-- url     : https://prove2.me/submissions/2bcca532-3dec-4bc5-a3a4-12cf5e3f5bc8

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_a3.hex_cd.Thm_AlonTarsiOhbaExtremal_extremal_formula_eq_bipartite
import Theorems.hex_63.hex_bb.Thm_AlonTarsiOhbaExtremal_four_mul_le_sq_add
import Theorems.hex_b9.hex_6d.Thm_AlonTarsiOhbaExtremal_sum_ceil_half_eq
import Theorems.hex_d0.hex_f6.Thm_AlonTarsiOhbaExtremal_sum_div2_le
import Theorems.hex_a2.hex_b7.Thm_AlonTarsiOhbaExtremal_sum_mul_pred

open AlonTarsiOhbaExtremal

theorem solution (n chi mi : Nat) (ms : List Nat)
    (hchi : 2 ≤ chi) (hmi : 1 ≤ mi) (hpos : ∀ m ∈ ms, 1 ≤ m)
    (hlen : ms.length = chi - 1) (hsum : mi + ms.sum = n) :
    (ms.map (fun mj => ((mi - 1) * (mj - 1) + 2) / 2)).sum + 1 - chi ≤ ((n - chi) * (n - chi)) / 8 ∧
    ((n - chi) * (n - chi)) / 8 ≤ (((n + 1) / 2 - 1) * (n / 2 - 1)) / 2 := by
  have hlen_le_sum : ms.length ≤ ms.sum := by
    clear hlen hsum hchi hmi mi n
    induction ms with
    | nil => simp
    | cons x xs ih =>
      have hx : 1 ≤ x := hpos x (List.mem_cons_self ..)
      have hxs := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
      simp only [List.length_cons, List.sum_cons]
      omega
  have hn_ge_chi : chi ≤ n := by omega
  have h1 : (ms.map (fun mj => ((mi - 1) * (mj - 1) + 2) / 2)).sum
      = (ms.map (fun mj => ((mi - 1) * (mj - 1)) / 2)).sum + ms.length := by
    have hmap : ms.map (fun mj => ((mi - 1) * (mj - 1) + 2) / 2)
        = (ms.map (fun mj => (mi - 1) * (mj - 1))).map (fun x => (x + 2) / 2) := by
      rw [List.map_map]; rfl
    have hmap2 : ms.map (fun mj => ((mi - 1) * (mj - 1)) / 2)
        = (ms.map (fun mj => (mi - 1) * (mj - 1))).map (· / 2) := by
      rw [List.map_map]; rfl
    rw [hmap, hmap2, sum_ceil_half_eq, List.length_map]
  have h2 : (ms.map (fun mj => ((mi - 1) * (mj - 1)) / 2)).sum
      ≤ ((ms.map (fun mj => (mi - 1) * (mj - 1))).sum) / 2 := by
    have hmap2 : ms.map (fun mj => ((mi - 1) * (mj - 1)) / 2)
        = (ms.map (fun mj => (mi - 1) * (mj - 1))).map (· / 2) := by
      rw [List.map_map]; rfl
    rw [hmap2]
    exact sum_div2_le _
  have h3 := sum_mul_pred (mi - 1) ms hpos
  have h4 := four_mul_le_sq_add (mi - 1) (ms.sum - ms.length)
  have hab : (mi - 1) + (ms.sum - ms.length) = n - chi := by omega
  rw [hab] at h4
  have hfirst : (ms.map (fun mj => ((mi - 1) * (mj - 1) + 2) / 2)).sum + 1 - chi
      ≤ ((n - chi) * (n - chi)) / 8 := by
    rw [h1, hlen]
    rw [h3] at h2
    omega
  have hsecond : ((n - chi) * (n - chi)) / 8 ≤ (((n + 1) / 2 - 1) * (n / 2 - 1)) / 2 := by
    rw [← extremal_formula_eq_bipartite n (by omega)]
    have hle : n - chi ≤ n - 2 := by omega
    have hsq : (n - chi) * (n - chi) ≤ (n - 2) * (n - 2) := Nat.mul_le_mul hle hle
    omega
  exact ⟨hfirst, hsecond⟩
