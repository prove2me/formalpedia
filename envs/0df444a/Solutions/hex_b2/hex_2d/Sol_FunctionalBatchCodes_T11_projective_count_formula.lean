-- Prove2me | solution 1 for FunctionalBatchCodes.T11_projective_count_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:17:07.135018+00:00
-- url     : https://prove2.me/submissions/05650109-e848-4f87-9cc0-868e2c97f24d

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem solution (q s : Nat) (hq : 1 ≤ q) :
    (q - 1) * projCount q s + 1 = powQ q s := by
  induction s with
  | zero => simp [projCount, powQ]
  | succ k ih =>
    simp only [projCount, powQ]
    rw [Nat.mul_add, Nat.mul_one]
    have hmul : (q - 1) * (q * projCount q k) = q * ((q - 1) * projCount q k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) q, Nat.mul_assoc]
    rw [hmul]
    have hq1 : q * ((q - 1) * projCount q k) + q = q * ((q - 1) * projCount q k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hsub : q - 1 + 1 = q := by omega
    rw [Nat.add_assoc, hsub, hq1, ih]
