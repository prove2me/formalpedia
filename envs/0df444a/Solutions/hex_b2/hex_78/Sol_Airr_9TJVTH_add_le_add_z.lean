-- Prove2me | solution 1 for Airr_9TJVTH.add_le_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:19:16.768241+00:00
-- url     : https://prove2.me/submissions/5403eff0-b739-49d5-a2c2-013850e29426

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction h2 with
  | refl =>
    induction c with
    | zero => exact h1
    | succ k ih => exact Nat.succ_le_succ ih
  | step _ ih => exact Nat.le.step ih
