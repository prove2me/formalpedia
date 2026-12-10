-- Prove2me | solution 1 for YmPotentialScreening.succ_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:30:20.011859+00:00
-- url     : https://prove2.me/submissions/9a0437e0-c264-452f-82b8-c7f654c59b6a

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_d1.hex_6f.Thm_YmPotentialScreening_add_assoc_pure
import Theorems.hex_69.hex_46.Thm_YmPotentialScreening_add_comm_pure

open YmPotentialScreening

theorem solution (a b : Nat) : Nat.succ a * b = a * b + b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change Nat.succ a * k + Nat.succ a = a * k + a + Nat.succ k
    rw [ih]
    change Nat.succ ((a * k + k) + a) = Nat.succ ((a * k + a) + k)
    apply congrArg Nat.succ
    rw [add_assoc_pure, add_comm_pure k a, ← add_assoc_pure]
