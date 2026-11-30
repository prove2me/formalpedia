-- Prove2me | solution 1 for GlobalTheory.T.intertwiner_nonzero_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:39:29.746547+00:00
-- url     : https://prove2.me/submissions/f25c1af9-b1c8-4828-a19b-78a812779be6

import Mathlib
import Definitions.hex_c9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestriction
import Mathlib
import Definitions.hex_0b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestrictionStatement
import Theorems.hex_49.hex_cd.Thm_GlobalTheory_intertwining_peel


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
theorem _root_.solution : ∀ {H V U Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H V) (σ : Representation ℂ H U)
    (θ : Representation ℂ H Y) {ι : Type} [Fintype ι] (E : ι → ρ.IntertwiningMap σ)
    (R S : Subrepresentation ρ) (φ : S.toRepresentation.IntertwiningMap θ) (s : S.toSubmodule),
    (s : V) ∈ R.toSubmodule → φ s ≠ 0 → (∀ v ∈ R.toSubmodule, (∀ i, E i v = 0) → v = 0) →
    ∃ (S' : Subrepresentation σ) (φ' : S'.toRepresentation.IntertwiningMap θ), φ' ≠ 0 := by
  first | exact @GlobalTheory.intertwining_peel | exact GlobalTheory.intertwining_peel | (intros; apply GlobalTheory.intertwining_peel <;> assumption)
end _root_.GlobalTheory.T
