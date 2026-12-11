-- Prove2me | solution 1 for SunflowerBehrendV2.IntVec.dot_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:52:14.113312+00:00
-- url     : https://prove2.me/submissions/ca71d67b-9f26-42be-b2b7-6a9058061f2b

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {m : Nat} (x y : IntVec m) : dot x y = dot y x := by
  induction x with
  | nil => cases y; rfl
  | cons a x ih =>
    cases y with
    | cons b y => simp only [dot]; rw [ih y, Int.mul_comm]
