-- Prove2me | solution 1 for GlobalTheory.CasimirOrder.adjugate_gram_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:13.166807+00:00
-- url     : https://prove2.me/submissions/781b9b8f-3ece-4aec-9514-c0b15a5b9ae8

import Mathlib
import Definitions.hex_70.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntForm
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
import Theorems.hex_28.hex_0f.Thm_GlobalTheory_CasimirOrder_form_apply
import Theorems.hex_d8.hex_42.Thm_GlobalTheory_CasimirOrder_gram_transpose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CasimirOrder.form_apply

set_option autoImplicit false
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix
variable {O : Type} [Ring O]
variable {r : ℕ}
namespace GlobalTheory.CasimirOrder
theorem _root_.solution {x : Fin r → O} {s : O →+ O} {φ : O →+ ℤ} (hs : ∀ a b, s (a * b) = s b * s a)
    (hss : ∀ a, s (s a) = a) (hφs : ∀ a, φ (s a) = φ a) (i j : Fin r) :
    (gram x s φ).adjugate i j = (gram x s φ).adjugate j i := by
  have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℤ => M i j) (adjugate_transpose (gram x s φ))
  rw [gram_transpose hs hss hφs] at h
  simpa using h.symm
end GlobalTheory.CasimirOrder
