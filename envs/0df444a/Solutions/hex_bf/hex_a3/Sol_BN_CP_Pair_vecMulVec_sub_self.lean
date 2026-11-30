-- Prove2me | solution 1 for BN.CP.Pair.vecMulVec_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:51:55.54313+00:00
-- url     : https://prove2.me/submissions/3549a9e7-a98f-445b-b6ab-76ce6327aaf4

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution (x y : n → ℝ) :
    vecMulVec (x - y) (x - y) =
      vecMulVec x x - vecMulVec x y - vecMulVec y x + vecMulVec y y := by
  rw [sub_vecMulVec, vecMulVec_sub, vecMulVec_sub]
  abel
end BN
