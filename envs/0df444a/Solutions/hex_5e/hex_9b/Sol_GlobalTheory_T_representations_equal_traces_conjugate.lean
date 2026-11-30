-- Prove2me | solution 1 for GlobalTheory.T.representations_equal_traces_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:45:36.473023+00:00
-- url     : https://prove2.me/submissions/fbdf3a65-9505-4548-8ef1-71e5be01f453

import Mathlib
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugate
import Mathlib
import Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationsEqualTracesConjugateStatement
import Theorems.hex_87.hex_9e.Thm_GlobalTheory_conj_of_trace_central_idem_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : Type) [Fintype I] [DecidableEq I] (m g : ℕ), 0 < m → ∀ (σ σ' : (I → Matrix (Fin m) (Fin m) ℂ) →ₐ[ℂ] Matrix (Fin g) (Fin g) ℂ), (∀ τ, (σ (Pi.single τ 1)).trace = (σ' (Pi.single τ 1)).trace) → ∃ h : Matrix (Fin g) (Fin g) ℂ, IsUnit h ∧ ∀ x, σ' x * h = h * σ x := by
  first | exact @GlobalTheory.conj_of_trace_central_idem_eq | exact GlobalTheory.conj_of_trace_central_idem_eq | (intros; apply GlobalTheory.conj_of_trace_central_idem_eq <;> assumption)
end _root_.GlobalTheory.T
