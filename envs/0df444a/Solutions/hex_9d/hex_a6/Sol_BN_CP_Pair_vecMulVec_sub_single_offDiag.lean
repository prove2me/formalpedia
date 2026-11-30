-- Prove2me | solution 1 for BN.CP.Pair.vecMulVec_sub_single_offDiag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:23:01.591196+00:00
-- url     : https://prove2.me/submissions/ce5dd29a-a0a4-4798-8b0c-d8eaa9e27972

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Data.Finset.Prod
import Definitions.hex_c3.hex_02.Def_BN_CP_Pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_46.hex_28.Thm_BN_vecMulVec_sub_single_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution {p q x y : n} (hpq : p ≠ q) (hxy : x ≠ y)
    (hpair : ({p, q} : Set n) ≠ {x, y}) :
    vecMulVec (e p - e q) (e p - e q) x y = 0 := by
  rw [vecMulVec_sub_single_apply hpq]
  split_ifs with h1 h2 h3 h4
  · exact (hxy (h1.1.trans h1.2.symm)).elim
  · exact (hxy (h2.1.trans h2.2.symm)).elim
  · exact (hpair (by simp [h3.1, h3.2])).elim
  · exact (hpair (by simp [h4.1, h4.2, Set.pair_comm])).elim
  · rfl
end BN
