-- Prove2me | solution 2 for IntegralResistanceCore.three_mul_sumConsecProd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:12:43.714971+00:00
-- url     : https://prove2.me/submissions/5cbffb27-77d7-4cb2-b0b5-efa744be4221

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (m : Nat) :
    3 * sumConsecProd m = m * (m + 1) * (m + 2) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumConsecProd
    rw [Nat.mul_add, ih]
    have h1 : k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2))
        = (k + 3) * ((k + 1) * (k + 2)) := by
      rw [Nat.mul_assoc k (k + 1) (k + 2), ← Nat.add_mul]
    rw [h1]
    calc
      (k + 3) * ((k + 1) * (k + 2)) = ((k + 1) * (k + 2)) * (k + 3) := Nat.mul_comm _ _
