-- Prove2me | solution 1 for GlobalTheory.Harm.colDer_X_xVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:11:44.466447+00:00
-- url     : https://prove2.me/submissions/348e710d-014c-4a1a-84dd-b6589d788463

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_0b.hex_e6.Thm_GlobalTheory_Harm_colDer_apply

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
theorem _root_.solution [DecidableEq T] [DecidableEq κ] (t t' : T) (k l j : κ) (a : Fin p) :
    colDer R p q t k l (X (xVar t' a j)) = if t' = t ∧ j = l then X (xVar t a k) else 0 := by
  rw [colDer_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [pderiv_X, Pi.single_apply]
  · have (a' : Fin p) : (xVar t' a j : Var T p q κ) ≠ xVar t a' l := by
      intro e; simp only [Prod.mk.injEq] at e; exact h ⟨e.1, e.2.2⟩
    simp [pderiv_X, Pi.single_apply, this]
end GlobalTheory.Harm
