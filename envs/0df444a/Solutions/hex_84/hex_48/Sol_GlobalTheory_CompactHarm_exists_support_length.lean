-- Prove2me | solution 1 for GlobalTheory.CompactHarm.exists_support_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:36:35.371721+00:00
-- url     : https://prove2.me/submissions/cb6f4843-09fd-4dcf-a641-a9b401f2c5ac

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (a : Fin k → ℕ) (ha : Antitone a) :
    ∃ p ≤ k, ∀ c : Fin k, 0 < a c ↔ (c : ℕ) < p := by
  classical
  have hex : ∃ n : ℕ, ∀ c : Fin k, n ≤ c → a c = 0 := ⟨k, fun c hc => by have := c.2; omega⟩
  refine ⟨Nat.find hex, Nat.find_min' _ fun c hc => by have := c.2; omega, fun c => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · by_contra hc
    have := Nat.find_spec hex c (by omega)
    omega
  · have := Nat.find_min hex h
    push Not at this
    obtain ⟨c', h1, h2⟩ := this
    have : a c' ≤ a c := ha h1
    omega
end GlobalTheory.CompactHarm
