-- Prove2me | solution 3 for QEC.Coding.BDL26LevelTwoDecoder.toActualError_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:53:44.551567+00:00
-- url     : https://prove2.me/submissions/aa08f5b8-bccd-4aa8-9427-787f4a1d1fdf

import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoDecoder
open BDL26FiniteTannerSquare BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26TannerLocalRegularity BDL26RZMap1CoordinateBridge
open MultiscaleDecoder
theorem solution (S : OddScale) : toActualError S 0 = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toActualError; first | rfl | simp_all | ring | omega | grind | aesop)
