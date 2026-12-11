-- Prove2me | solution 1 for Airr_9CEV3D.qnum_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:53:21.60454+00:00
-- url     : https://prove2.me/submissions/e07180cb-6174-4076-8ac8-6df1cc4289e2

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem solution (q m : Nat) (hm : 1 ≤ m) : 1 ≤ qnum q m := by
  cases m with
  | zero => omega
  | succ m => simp only [qnum]; omega
