-- Prove2me | solution 1 for BornRigidity.positivity_repair_constant_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:37:18.211274+00:00
-- url     : https://prove2.me/submissions/3b785320-b0da-4ec6-865d-cdaf76cf4ca1

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (d : Nat) (hd : d >= 2) :
    2 * (d - 1) * (d - 1) * (d * (d + 1)) = (d * (d + 1)) * 2 * ((d - 1) * (d - 1)) := by
  have _ := hd
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
