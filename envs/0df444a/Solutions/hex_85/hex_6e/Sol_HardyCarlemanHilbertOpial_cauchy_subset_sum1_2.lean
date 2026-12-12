-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.cauchy_subset_sum1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:41:04.546592+00:00
-- url     : https://prove2.me/submissions/e0dbf3ac-76a7-4aa2-8177-73a6921208f8

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_9c.hex_4e.Thm_HardyCarlemanHilbertOpial_pos_mul_nonneg_imp_nonneg
import Theorems.hex_d9.hex_b0.Thm_HardyCarlemanHilbertOpial_sq_le_zero_imp_zero
import Theorems.hex_01.hex_bb.Thm_HardyCarlemanHilbertOpial_sq_nonneg_int
import Theorems.hex_41.hex_6d.Thm_HardyCarlemanHilbertOpial_sum1_nonneg

open HardyCarlemanHilbertOpial

theorem solution (w f : Nat → Int)
    (hw : ∀ k, 1 ≤ k → w k = 0 ∨ w k = 1)
    (hf0 : ∀ k, 1 ≤ k → w k = 0 → f k = 0) :
    ∀ N : Nat, (sum1 f N) ^ 2 ≤ sum1 w N * sum1 (fun k => f k ^ 2) N
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := solution w f hw hf0 n
    simp only [sum1]
    rcases hw (n + 1) (by omega) with h0 | h1
    · have hf : f (n + 1) = 0 := hf0 (n + 1) (by omega) h0
      rw [h0, hf]
      have h0sq : (0 : Int) ^ 2 = 0 := by decide
      rw [h0sq]; grind
    · rw [h1]
      have hc_nn : 0 ≤ sum1 w n := sum1_nonneg (fun k hk => by rcases hw k hk with h | h <;> omega) n
      by_cases hc0 : sum1 w n = 0
      · have hS0 : sum1 f n = 0 := sq_le_zero_imp_zero (by rw [hc0] at ih; omega)
        rw [hc0, hS0]
        have hQ_nn : 0 ≤ sum1 (fun k => f k ^ 2) n :=
          sum1_nonneg (fun k _ => sq_nonneg_int (f k)) n
        grind
      · have hc_pos : 0 < sum1 w n := by omega
        have hmul : 0 ≤ sum1 w n *
            ((sum1 w n + 1) * (sum1 (fun k => f k ^ 2) n + f (n + 1) ^ 2)
              - (sum1 f n + f (n + 1)) ^ 2) := by
          have hrew : sum1 w n *
              ((sum1 w n + 1) * (sum1 (fun k => f k ^ 2) n + f (n + 1) ^ 2)
                - (sum1 f n + f (n + 1)) ^ 2)
              = (sum1 w n + 1) * (sum1 w n * sum1 (fun k => f k ^ 2) n - (sum1 f n) ^ 2)
                + (sum1 w n * f (n + 1) - sum1 f n) ^ 2 := by grind
          rw [hrew]
          exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg_int _)
        have hnn := pos_mul_nonneg_imp_nonneg hc_pos hmul
        omega
