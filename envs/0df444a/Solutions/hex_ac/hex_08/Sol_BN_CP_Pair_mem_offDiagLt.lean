-- Prove2me | solution 1 for BN.CP.Pair.mem_offDiagLt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:04:51.789925+00:00
-- url     : https://prove2.me/submissions/b50c2726-9d20-4fb8-bf21-b5730ce93be5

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
variable [LinearOrder n]
namespace BN
theorem _root_.solution {i j : n} : (i, j) ∈ offDiagLt ↔ i < j := by
  constructor
  · intro h
    simp [offDiagLt, Finset.mem_filter, Finset.mem_offDiag] at h
    exact h.2
  · intro h
    simp [offDiagLt, Finset.mem_filter, Finset.mem_offDiag, h.ne, h]
end BN
