-- Prove2me | solution 1 for BN.CP.Pair.vecMulVec_add_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:53:47.213303+00:00
-- url     : https://prove2.me/submissions/de167518-45cc-49da-bd60-e01195d98170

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
    vecMulVec (x + y) (x + y) =
      vecMulVec x x + vecMulVec x y + vecMulVec y x + vecMulVec y y := by
  rw [add_vecMulVec, vecMulVec_add, vecMulVec_add]
  abel
end BN
