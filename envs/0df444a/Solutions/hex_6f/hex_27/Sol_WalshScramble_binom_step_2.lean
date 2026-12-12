-- Prove2me | solution 2 for WalshScramble.binom_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:38:34.431511+00:00
-- url     : https://prove2.me/submissions/1993efa9-d7c2-4e9d-af8d-303f69bc6245

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_ba.hex_85.Thm_WalshScramble_binom_one

open WalshScramble

theorem solution (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ j => simp [binom]
  | succ m ih =>
    cases k with
    | zero =>
      have hb : binom (m + 2) 1 = m + 2 := binom_one (m + 2)
      have hb0 : binom (m + 1) 0 = 1 := rfl
      rw [hb, hb0, Nat.one_mul, Nat.mul_one]
    | succ j =>
      have hA := ih j
      have hB := ih (j + 1)
      have hdef : binom (m + 2) (j + 2) = binom (m + 1) (j + 1) + binom (m + 1) (j + 2) := rfl
      have hdef2 : binom (m + 1) (j + 1) = binom m j + binom m (j + 1) := rfl
      have hD : (j + 1 + 1) * binom (m + 1) (j + 1) =
                (j + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hE : (m + 1) * binom m j + (m + 1) * binom m (j + 1) =
                (m + 1) * binom (m + 1) (j + 1) := by
        rw [← Nat.mul_add, ← hdef2]
      have hF : (m + 1 + 1) * binom (m + 1) (j + 1) =
                (m + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      calc (j + 1 + 1) * binom (m + 1 + 1) (j + 1 + 1)
          = (j + 1 + 1) * (binom (m + 1) (j + 1) + binom (m + 1) (j + 1 + 1)) := by rw [hdef]
        _ = (j + 1 + 1) * binom (m + 1) (j + 1) + (j + 1 + 1) * binom (m + 1) (j + 1 + 1) := Nat.mul_add _ _ _
        _ = (j + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) + (m + 1) * binom m (j + 1) := by rw [hD, hB]
        _ = (m + 1) * binom m j + binom (m + 1) (j + 1) + (m + 1) * binom m (j + 1) := by rw [hA]
        _ = ((m + 1) * binom m j + (m + 1) * binom m (j + 1)) + binom (m + 1) (j + 1) := by omega
        _ = (m + 1) * binom (m + 1) (j + 1) + binom (m + 1) (j + 1) := by rw [hE]
        _ = (m + 1 + 1) * binom (m + 1) (j + 1) := hF.symm
