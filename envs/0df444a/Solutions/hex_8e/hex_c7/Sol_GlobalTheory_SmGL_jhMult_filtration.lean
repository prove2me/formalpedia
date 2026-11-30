-- Prove2me | solution 1 for GlobalTheory.SmGL.jhMult_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:33:50.296048+00:00
-- url     : https://prove2.me/submissions/d07b00a9-12c1-408b-84e0-5649aa4e85b4

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable {F G V W U : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
namespace GlobalTheory.SmGL
theorem _root_.solution {σ : Representation F G W} (hσ : σ.IsIrreducible) {ρ : Representation F G V}
    {N : ℕ} (S : Fin (N + 1) → Subrepresentation ρ) (hS : Monotone S) (h0 : S 0 = ⊥)
    (h1 : S (Fin.last N) = ⊤) :
    jhMult σ ρ = ∑ t : Fin N, jhMult σ (subQuot (S t.succ) (S t.castSucc)) := by
  have key : ∀ (N : ℕ) (S : Fin (N + 1) → Subrepresentation ρ), Monotone S → S 0 = ⊥ →
      jhMult σ (S (Fin.last N)).toRepresentation =
        ∑ t : Fin N, jhMult σ (subQuot (S t.succ) (S t.castSucc)) := by
    intro N
    induction N with
    | zero =>
      intro S _ h0
      rw [show Fin.last 0 = 0 from rfl, h0, Finset.univ_eq_empty, Finset.sum_empty]
      have : Subsingleton (⊥ : Subrepresentation ρ).toSubmodule :=
        inferInstanceAs (Subsingleton (⊥ : Submodule F V))
      exact jhMult_of_subsingleton hσ _
    | succ N ih =>
      intro S hS h0
      rw [Fin.sum_univ_castSucc, jhMult_of_le hσ (hS (Fin.le_last (Fin.last N).castSucc)),
        ih (fun t => S t.castSucc) (fun a b h => hS h) h0]
      rfl
  rw [← key N S hS h0, h1]
  exact (jhMult_congr_right σ (topEquiv ρ)).symm
end GlobalTheory.SmGL
