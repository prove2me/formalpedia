-- Prove2me | solution 2 for GlobalTheory.CommTriang.blockOne_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T14:35:04.586777+00:00
-- url     : https://prove2.me/submissions/09ac52eb-1de2-4e24-ab8e-6441e61d28b8

import Mathlib
import Definitions.hex_9c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBis
import Definitions.hex_60.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisFurther
import Definitions.hex_2b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCommonEigenvectorCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.CommTriang
open Matrix
variable {k : Type} [Field k] {n : ℕ}
theorem solution (Q : Matrix (Fin n) (Fin n) k) (a : Fin n) : blockOne Q a.succ 0 = 0 := by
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
  | (try unfold blockOne; try unfold a.succ; first | rfl | simp_all | ring | omega | grind | aesop)
