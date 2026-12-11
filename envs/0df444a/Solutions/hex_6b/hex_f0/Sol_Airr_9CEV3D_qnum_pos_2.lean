-- Prove2me | solution 2 for Airr_9CEV3D.qnum_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:56:46.027129+00:00
-- url     : https://prove2.me/submissions/54df7a6a-3e5f-4043-b980-15e9620b5485

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q m : Nat) (hm : 1 ≤ m) : 1 ≤ qnum q m := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold qnum
    omega
