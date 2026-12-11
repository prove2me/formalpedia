-- Prove2me | solution 1 for SunflowerBehrendV2.filter_partition_length
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:52:35.594925+00:00
-- url     : https://prove2.me/submissions/2d271b32-678f-41bd-be2e-ba221e5e4642

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter_cons, h] <;> omega
