-- Prove2me | solution 2 for SunflowerBehrendV2.IntVec.dot_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:52:19.077092+00:00
-- url     : https://prove2.me/submissions/73390c16-3e5b-491e-afda-14b04c09ba4b

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {m : Nat} (x y : IntVec m) : dot x y = dot y x := by
  induction x with
  | nil => cases y; rfl
  | cons a rest ih =>
      cases y with | cons b rest' =>
      simp only [dot, Int.mul_comm a b, ih rest']
