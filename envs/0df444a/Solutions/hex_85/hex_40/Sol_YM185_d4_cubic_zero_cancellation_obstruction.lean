-- Prove2me | solution 1 for YM185.d4_cubic_zero_cancellation_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:50:15.69396+00:00
-- url     : https://prove2.me/submissions/9c23abcb-ef8b-4083-bcec-5b0a04de9234

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
import Theorems.hex_97.hex_11.Thm_YM185_nat_mul_assoc_c

open YM185

theorem solution
    (ns q : Nat)
    (hns : 0 < ns) :
    (8 * 2 = 16) ∧
    (6 * 3 = 18) ∧
    (16 + 18 = 34) ∧
    (8 * 6 / 4 = 12) ∧
    (6 * 12 / 4 = 18) ∧
    (2 * 12 + 18 / 3 = 30) ∧
    (2 * 30 = 5 * 12) ∧
    (12 * (q + 3 * ns) + 18 * ns = 12 * q + 54 * ns) ∧
    (12 * q < 12 * (q + 3 * ns) + 18 * ns) := by
  have h1 : 12 * (q + 3 * ns) = 12 * q + 36 * ns :=
    Eq.trans (Nat.mul_add 12 q (3 * ns)) (congrArg (12 * q + ·) (nat_mul_assoc_c 12 3 ns).symm)
  have h2 : 36 * ns + 18 * ns = 54 * ns := (nat_add_mul_c 36 18 ns).symm
  have hid : 12 * (q + 3 * ns) + 18 * ns = 12 * q + 54 * ns :=
    Eq.trans (congrArg (· + 18 * ns) h1)
      (Eq.trans (Nat.add_assoc (12 * q) (36 * ns) (18 * ns)) (congrArg (12 * q + ·) h2))
  have h54 : 0 < 54 * ns :=
    Nat.mul_zero 54 ▸ Nat.mul_lt_mul_of_pos_left hns (Nat.succ_pos 53)
  have hlt : 12 * q < 12 * (q + 3 * ns) + 18 * ns :=
    hid.symm ▸ (Nat.add_zero (12 * q) ▸ Nat.add_lt_add_left h54 (12 * q))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hid, hlt⟩
