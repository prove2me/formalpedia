-- Prove2me | solution 2 for QEC.QLDPC.QuantumCodeFamily.blockLength_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:30.336488+00:00
-- url     : https://prove2.me/submissions/44c83ee7-32de-471e-9ce7-b61ac0833679

import Definitions.hex_2f.hex_cc.Def_QEC_Coding_QLDPC_FiniteQuditCheckPresentation
import Definitions.hex_74.hex_40.Def_QEC_Coding_QLDPC_QuantumCodeFamily
import Theorems.hex_18.hex_99.Thm_QEC_QLDPC_FiniteQuditCheckPresentation_blockLength_eq_card
attribute [local simp] QEC.QLDPC.FiniteQuditCheckPresentation.blockLength_eq_card


set_option autoImplicit false
noncomputable section
open QEC QEC.QLDPC
universe u v w
open QEC.QLDPC.QuantumCodeFamily
variable {A : Type u} {ι : A → Type v} {κ : A → Type w}
variable [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Fintype (κ a)]
theorem solution (F : QuantumCodeFamily A ι κ) (a : A) :
    F.blockLength a = Fintype.card (ι a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
