-- Prove2me | solution 3 for QEC.QLDPC.QuantumCodeFamily.blockLength_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:18.718221+00:00
-- url     : https://prove2.me/submissions/c716ebac-7ce5-4a34-af6f-35c8dd8721b9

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold F.blockLength; try unfold Fintype.card; first | rfl | omega | ring | norm_num | simp_all | grind)
