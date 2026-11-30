-- Prove2me | solution 1 for GlobalTheory.CommTriang.conj_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T12:16:06.601405+00:00
-- url     : https://prove2.me/submissions/bb470bf3-262c-4b9d-add6-94c01b6ec951

import Mathlib
import Definitions.hex_9c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBis
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisFurther
import Definitions.hex_2b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCommonEigenvectorCommuting
import Theorems.hex_56.hex_59.Thm_GlobalTheory_CommTriang_blockOne_zero_zero
import Theorems.hex_0b.hex_d3.Thm_GlobalTheory_CommTriang_blockOne_zero_succ
import Theorems.hex_4f.hex_19.Thm_GlobalTheory_CommTriang_blockOne_succ_zero
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_CommTriang_blockOne_succ_succ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CommTriang.blockOne_zero_zero
attribute [local simp] GlobalTheory.CommTriang.blockOne_zero_succ
attribute [local simp] GlobalTheory.CommTriang.blockOne_succ_zero
attribute [local simp] GlobalTheory.CommTriang.blockOne_succ_succ

set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.CommTriang
open Matrix
variable {k : Type} [Field k] {n : ℕ}
namespace GlobalTheory.CommTriang
theorem _root_.solution (R Q : Matrix (Fin n) (Fin n) k) (S : Matrix (Fin (n+1)) (Fin (n+1)) k) (a b : Fin n) :
    (blockOne R * S * blockOne Q) a.succ b.succ = (R * S.submatrix Fin.succ Fin.succ * Q) a b := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ]
end GlobalTheory.CommTriang
