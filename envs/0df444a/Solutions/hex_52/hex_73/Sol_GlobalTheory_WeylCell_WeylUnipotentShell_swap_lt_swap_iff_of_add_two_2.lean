-- Prove2me | solution 2 for GlobalTheory.WeylCell.WeylUnipotentShell.swap_lt_swap_iff_of_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:49.745157+00:00
-- url     : https://prove2.me/submissions/3945133c-2aa5-47e2-9db5-a38ca9ba66ab

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_e7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylRepInvMulDiag
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory
open GlobalTheory.WeylCell
open GlobalTheory.WeylCell.WeylUnipotentShell
theorem solution {n : ℕ} (A A' a b : Fin n) (hA : A'.val = A.val + 2) (hab : a < b) :
    Equiv.swap A A' a < Equiv.swap A A' b ↔ (a < A ∨ A' < b) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Equiv.swap; first | tauto | simp_all | grind | aesop)
