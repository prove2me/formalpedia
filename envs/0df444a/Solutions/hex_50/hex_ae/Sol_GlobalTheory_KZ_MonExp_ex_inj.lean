-- Prove2me | solution 1 for GlobalTheory.KZ.MonExp.ex_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:54.040148+00:00
-- url     : https://prove2.me/submissions/8ec84b77-7ef3-40bd-b24b-f52869df033f

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
import Theorems.hex_3b.hex_9b.Thm_GlobalTheory_KZ_MonExp_ex_zero
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MonExp
namespace GlobalTheory.KZ.MonExp
theorem _root_.solution (w : ℕ) {i j : Fin (w + 1)} (h : ex w i = ex w j) : i = j := by
  apply Fin.ext
  have := congrArg (fun d => d 0) h
  simpa [ex_zero] using this
end GlobalTheory.KZ.MonExp
