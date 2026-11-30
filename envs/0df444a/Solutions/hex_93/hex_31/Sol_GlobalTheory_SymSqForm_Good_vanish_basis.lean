-- Prove2me | solution 1 for GlobalTheory.SymSqForm.Good.vanish_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:47:37.939621+00:00
-- url     : https://prove2.me/submissions/6532a2d4-1a63-442b-a865-b99eb2099637

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_02.hex_66.Thm_GlobalTheory_SymSqForm_Q_comm
import Theorems.hex_ab.hex_cb.Thm_GlobalTheory_SymSqForm_Good_vanish_off
import Theorems.hex_9a.hex_59.Thm_GlobalTheory_SymSqForm_Good_off_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}
namespace GlobalTheory.SymSqForm
namespace Good
theorem _root_.solution (hf : Good f) (h0 : ∀ a, f (Q (e a) (e a)) (Q (e a) (e a)) = 0)
    (i j k l : Fin n) : f (Q (e i) (e j)) (Q (e k) (e l)) = 0 := by
  have hd : f (Q (e i) (e j)) (Q (e i) (e j)) = 0 := by
    by_cases hij : i = j
    · rw [← hij]; exact h0 i
    · exact hf.off_diag h0 i j hij
  by_cases h : (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩
    · rw [← hk, ← hl]; exact hd
    · rw [← hk, ← hl, Q_comm (e j) (e i)]; exact hd
  · exact hf.vanish_off i j k l h
end Good
end GlobalTheory.SymSqForm
