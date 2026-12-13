-- Prove2me | solution 2 for GlobalTheory.LipschitzTR.remb_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:21.107168+00:00
-- url     : https://prove2.me/submissions/b527453a-1d89-4f31-972f-16e6eb7c6956

import Mathlib
import Definitions.hex_e8.hex_bb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceDualDifferent
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField nonZeroDivisors
open GlobalTheory GlobalTheory.LipschitzTR
variable (F : Type) [Field F] [NumberField F]
variable {F}
theorem solution (a : F) (τ : F →+* ℝ) : remb F a τ = τ a := by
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
  | (try unfold remb; first | rfl | simp_all | ring | omega | grind | aesop)
