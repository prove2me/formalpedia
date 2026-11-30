-- Prove2me | solution 1 for GlobalTheory.Harm.colWeight_single_yVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:54:03.112289+00:00
-- url     : https://prove2.me/submissions/724ce5ce-cd2e-4965-9cbc-c8cc3468bb40

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [DecidableEq T] [DecidableEq κ] (t t' : T) (b : Fin q) (k j : κ) :
    colWeight (Finsupp.single (yVar t' b j : Var T p q κ) 1) t k =
      if t' = t ∧ j = k then -1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [colWeight, Finsupp.single_apply]
  · have (b' : Fin q) : (yVar t' b j : Var T p q κ) ≠ yVar t b' k := by
      intro e; simp only [Prod.mk.injEq] at e; exact h ⟨e.1, e.2.2⟩
    simp [colWeight, Finsupp.single_apply, this]
end GlobalTheory.Harm
