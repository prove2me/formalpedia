-- Prove2me | solution 1 for SunflowerBehrendV2.mem_setInter
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:53:41.071685+00:00
-- url     : https://prove2.me/submissions/e8001e01-14c0-47c0-b007-12865bcae5b6

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {x : Nat} {A B : List Nat} :
    x ∈ setInter A B ↔ x ∈ A ∧ x ∈ B := by
  simp [setInter]
