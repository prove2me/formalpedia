-- Prove2me | solution 1 for BN.CP.Pair.pairLeft_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:13.421016+00:00
-- url     : https://prove2.me/submissions/b39ac0e4-55b4-45f0-8ede-33985307fd92

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {p : n → ℝ} (hp : 0 ≤ p) (i j : n) : 0 ≤ pairLeft p i j := by
  intro k
  simp only [pairLeft]
  split_ifs
  · exact add_nonneg (hp i) (hp j)
  · exact le_rfl
  · exact hp k
end BN
