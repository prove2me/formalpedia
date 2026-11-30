-- Prove2me | solution 1 for GlobalTheory.FinGL.PosOne.edgeSum_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:55:19.97608+00:00
-- url     : https://prove2.me/submissions/15003899-a950-4093-aa71-795a390f1458

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspaceStatement
import Definitions.hex_d8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityEqSumDegenerate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.PosOne
open GlobalTheory.FinGL Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.PosOne
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] (h : ∀ a b, E a b → b.val = a.val + 1) :
    edgeSum E (1 : GL (Fin n) F) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hE
  · have := h _ _ hE
    rw [Units.val_one, one_apply_ne (fun e => by rw [e] at this; omega)]
  · rfl
end GlobalTheory.FinGL.PosOne
