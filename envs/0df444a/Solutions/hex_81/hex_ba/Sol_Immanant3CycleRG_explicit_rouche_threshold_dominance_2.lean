-- Prove2me | solution 2 for Immanant3CycleRG.explicit_rouche_threshold_dominance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:02:59.183431+00:00
-- url     : https://prove2.me/submissions/7f6111a2-8e9e-4402-8347-023e9c7d9c6a

import Mathlib.Tactic
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (w s : Nat) (hw : 1 ≤ w)
    (hs : 4 * w * w * 9 ^ w ≤ s) :
    16 * w * w ≤ 2 * s + 1 ∧ 8 * w * w * 9 ^ w < 2 * s + 1 := by
  have h9 : 9 ≤ 9 ^ w := by
    calc 9 = 9 ^ 1 := by norm_num
      _ ≤ 9 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have hww : 0 ≤ w * w := Nat.zero_le _
  have h1 : 4 * w * w * 9 ≤ 4 * w * w * 9 ^ w := Nat.mul_le_mul_left _ h9
  constructor
  · nlinarith
  · nlinarith
