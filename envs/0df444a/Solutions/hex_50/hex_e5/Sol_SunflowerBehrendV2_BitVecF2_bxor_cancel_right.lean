-- Prove2me | solution 1 for SunflowerBehrendV2.BitVecF2.bxor_cancel_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:54:58.9782+00:00
-- url     : https://prove2.me/submissions/3069243e-64cb-4525-8e70-8c0600a16d58

import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {b : Nat} (u v : BitVecF2 b) :
    bxor (bxor u v) v = u := by
  induction u with
  | nil => cases v; rfl
  | cons a u ih =>
    cases v with
    | cons c v => simp only [bxor]; rw [ih v]; cases a <;> cases c <;> rfl
