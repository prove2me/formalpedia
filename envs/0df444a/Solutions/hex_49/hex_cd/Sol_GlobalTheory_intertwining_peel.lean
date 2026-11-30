-- Prove2me | solution 1 for GlobalTheory.intertwining_peel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:33:00.508227+00:00
-- url     : https://prove2.me/submissions/9e98888a-4986-4268-91d4-49fbc8879dea

import Mathlib
import Definitions.hex_c9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerNonzeroRestriction
import Theorems.hex_db.hex_fa.Thm_GlobalTheory_intertwining_peel_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Representation
namespace GlobalTheory
theorem _root_.solution {H V U Y : Type} [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H V) (σ : Representation ℂ H U)
    (θ : Representation ℂ H Y) {ι : Type} [Fintype ι] (E : ι → ρ.IntertwiningMap σ)
    (R S : Subrepresentation ρ) (φ : S.toRepresentation.IntertwiningMap θ) (s : S.toSubmodule) :
    (s : V) ∈ R.toSubmodule → φ s ≠ 0 → (∀ v ∈ R.toSubmodule, (∀ i, E i v = 0) → v = 0) →
    ∃ (S' : Subrepresentation σ) (φ' : S'.toRepresentation.IntertwiningMap θ), φ' ≠ 0 := by
  intro hsR hs hinj
  exact intertwining_peel_finset ρ σ θ E S φ Finset.univ R s hsR hs
    (fun v hv h => hinj v hv (fun i => h i (Finset.mem_univ i)))
end GlobalTheory
