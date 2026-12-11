-- Prove2me | solution 1 for SunflowerBehrendV2.BitVecF2.bxor_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:55:19.807283+00:00
-- url     : https://prove2.me/submissions/35e0bc02-d405-490b-8b52-a67bf6a97028

import Mathlib.Tactic.Ring
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {b : Nat} (u v : BitVecF2 b) :
    bxor u v = zero b ↔ u = v := by
  induction u with
  | nil => cases v; simp [bxor, zero]
  | cons a u ih =>
    cases v with
    | cons c v =>
      simp only [bxor, zero, BitVecF2.cons.injEq]
      rw [ih v]
      cases a <;> cases c <;> simp
