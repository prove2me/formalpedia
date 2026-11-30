-- Prove2me | solution 1 for GlobalTheory.T.product_inequalities_force_equality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:45.774331+00:00
-- url     : https://prove2.me/submissions/a6b55bbd-1bbd-44df-afe0-af25cf18e80e

import Mathlib
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEquality
import Definitions.hex_18.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEqualityStatement
import Theorems.hex_c4.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_GR_grcount
import Theorems.hex_f1.hex_64.Thm_PositivityTheory_HtPt_Rh_grcount


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T S : Type) [Fintype T] [Fintype S] (a b : ℕ), 0 < a → 0 < b → ∀ (x D d : T → S → NNReal) (r : S → NNReal) (cA cN cO : NNReal), cN ≠ 0 → (∀ t s, x t s ≤ D t s) → ∏ t, ∏ s, D t s = cA → (∏ t, ∏ s, x t s) ^ (a * b) = cN ^ 2 → cA ^ (a * b) = cN ^ 2 → (∀ s, ∏ t, d t s ≤ r s) → ∏ s, r s = cO → ∏ t, ∏ s, d t s = (∏ t, ∏ s, x t s) ^ b → cO ^ a = cN ^ 2 → (∀ t s, D t s = x t s) ∧ ∀ s, ∏ t, d t s = r s := by
  first | exact @GlobalTheory.CompanionTheory.Ar.GR.grcount | exact GlobalTheory.CompanionTheory.Ar.GR.grcount | (intros; apply GlobalTheory.CompanionTheory.Ar.GR.grcount <;> assumption)
end _root_.GlobalTheory.T
