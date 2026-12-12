-- Prove2me | solution 1 for MacWilliamsChi2Coding.choose_log_concave
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:37:43.59437+00:00
-- url     : https://prove2.me/submissions/48c57e13-4cbf-4e98-a0cb-491e3711dba3

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_e8.hex_6b.Thm_MacWilliamsChi2Coding_choose_step_mul

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n j : Nat) (hj : 1 ≤ j) (hjn : j < n) :
    choose n (j - 1) * choose n (j + 1) ≤ choose n j * choose n j := by
  cases j with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ N =>
      have hs1 := choose_step_mul (N + 1) m (by omega)
      have hs2 := choose_step_mul (N + 1) (m + 1) (by omega)
      have hpos : 0 < (m + 2) * (N + 1 - m) := Nat.mul_pos (by omega) (by omega)
      have hle_coeff : (m + 1) * (N - m) ≤ (m + 2) * (N + 1 - m) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hscaled :
          (m + 2) * (N + 1 - m) * (choose (N + 1) m * choose (N + 1) (m + 2)) ≤
          (m + 2) * (N + 1 - m) * (choose (N + 1) (m + 1) * choose (N + 1) (m + 1)) := by
        have hrew :
            (m + 2) * (N + 1 - m) * (choose (N + 1) m * choose (N + 1) (m + 2)) =
            ((N + 1 - m) * choose (N + 1) m) * ((m + 2) * choose (N + 1) (m + 2)) := by
          have ha : (m + 2) * (N + 1 - m) * (choose (N + 1) m * choose (N + 1) (m + 2)) =
              (N + 1 - m) * ((m + 2) * (choose (N + 1) m * choose (N + 1) (m + 2))) := by
            rw [Nat.mul_comm (m + 2) (N + 1 - m), Nat.mul_assoc]
          have hb : (m + 2) * (choose (N + 1) m * choose (N + 1) (m + 2)) =
              choose (N + 1) m * ((m + 2) * choose (N + 1) (m + 2)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (m + 2) (choose (N + 1) m), Nat.mul_assoc]
          rw [ha, hb, ← Nat.mul_assoc]
        rw [hrew, ← hs1, hs2]
        have hsub : N + 1 - (m + 1) = N - m := by omega
        rw [hsub]
        have hrew2 :
            (m + 1) * choose (N + 1) (m + 1) * ((N - m) * choose (N + 1) (m + 1)) =
            (m + 1) * (N - m) * (choose (N + 1) (m + 1) * choose (N + 1) (m + 1)) := by
          rw [Nat.mul_assoc (m + 1), ← Nat.mul_assoc (choose (N + 1) (m + 1)) (N - m),
              Nat.mul_comm (choose (N + 1) (m + 1)) (N - m), Nat.mul_assoc (N - m),
              ← Nat.mul_assoc (m + 1) (N - m)]
        rw [hrew2]
        exact Nat.mul_le_mul_right _ hle_coeff
      exact Nat.le_of_mul_le_mul_left hscaled hpos
