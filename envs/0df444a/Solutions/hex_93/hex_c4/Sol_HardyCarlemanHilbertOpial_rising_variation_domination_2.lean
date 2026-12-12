-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.rising_variation_domination
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:41:21.278302+00:00
-- url     : https://prove2.me/submissions/369094f9-b1a2-4b76-b3c7-57b07450d9a1

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_27.hex_ba.Thm_HardyCarlemanHilbertOpial_pos_neg_decomposition
import Theorems.hex_41.hex_6d.Thm_HardyCarlemanHilbertOpial_sum1_nonneg

open HardyCarlemanHilbertOpial

theorem solution (y : Nat → Int) (hy0 : y 0 = 0) :
    ∀ N : Nat,
      sum1 (fun k => (y (k - 1) + y k) * posInc y k) N ≤ (sum1 (posInc y) N) ^ 2
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := solution y hy0 n
    simp only [sum1]
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    have hP_nn : 0 ≤ posInc y (n + 1) := by unfold posInc; split <;> omega
    have hQ_nn : 0 ≤ sum1 (negInc y) n :=
      sum1_nonneg (fun k _ => by unfold negInc; split <;> omega) n
    have hy_n := pos_neg_decomposition y hy0 n
    by_cases hle : y n ≤ y (n + 1)
    · have hp : posInc y (n + 1) = y (n + 1) - y n := by
        unfold posInc; rw [hsub]; simp [hle]
      have hterm : (y n + y (n + 1)) * posInc y (n + 1)
          = (2 * sum1 (posInc y) n + posInc y (n + 1)) * posInc y (n + 1)
            - 2 * sum1 (negInc y) n * posInc y (n + 1) := by
        rw [hp, hy_n]; grind
      have hdrop : 0 ≤ 2 * sum1 (negInc y) n * posInc y (n + 1) :=
        Int.mul_nonneg (by omega) hP_nn
      rw [hterm]; grind
    · have hp : posInc y (n + 1) = 0 := by
        unfold posInc; rw [hsub]; simp [hle]
      rw [hp]; grind
