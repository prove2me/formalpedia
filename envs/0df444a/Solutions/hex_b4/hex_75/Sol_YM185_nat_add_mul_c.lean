-- Prove2me | solution 1 for YM185.nat_add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:47:11.24418+00:00
-- url     : https://prove2.me/submissions/2c843dd4-aa7f-4ece-a230-eb65e8a4b3cc

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Eq.trans (Nat.mul_comm (a + b) c)
    (Eq.trans (Nat.mul_add c a b) (Nat.mul_comm c a ▸ Nat.mul_comm c b ▸ rfl))
