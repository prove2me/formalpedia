-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.abs_char
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:56:45.963221+00:00
-- url     : https://prove2.me/submissions/dafcfc6a-f328-4cab-8f86-b8d58a60e4c6

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_24.hex_db.Thm_SoberonConvexBody_Walsh4_charZ_eq_one_or_neg_one
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution (I : Index) (s : Pattern) : |char I s| = 1 := by
  rcases charZ_eq_one_or_neg_one I s with h | h <;> simp [char, h]
end SoberonConvexBody.Walsh4
