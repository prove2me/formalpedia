-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.conj_elem_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:01:25.714165+00:00
-- url     : https://prove2.me/submissions/3bf13813-9ba5-47a4-895e-d9598e31dec7

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_FinGL_RootExchange_conj_elem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.RootExchange
theorem _root_.solution {p q : Fin r} (h : p ≠ q) (t : F) {g : GL (Fin r) F} (hg : g ∈ unip F r) {i l : Fin r}
    (hil : i.val ≠ l.val) (h0 : p.val < i.val ∨ l.val < q.val) :
    ((g⁻¹ * elem h t * g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i l = 0 := by
  rw [conj_elem, Matrix.one_apply_ne (fun e => hil (congrArg _ e)), zero_add]
  rcases h0 with h0 | h0
  · rw [unip_lower ((unip F r).inv_mem hg) (show p < i from h0), zero_mul, zero_mul]
  · rw [unip_lower hg (show l < q from h0), mul_zero]
end GlobalTheory.FinGL.RootExchange
