-- Prove2me | solution 1 for GlobalTheory.T.unitary_congruence_lift_lie_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:33:54.303782+00:00
-- url     : https://prove2.me/submissions/d65ee3a1-a5f3-4553-b493-de222ad94664

import Mathlib
import Definitions.hex_63.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElement
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Theorems.hex_25.hex_ed.Thm_GlobalTheory_CayleyUnit_cayley_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R) (H X : Matrix n n R) (p w : R) (k : ℕ), (∀ a, τ (τ a) = a) → τ p = p → w + τ w = 1 → (∀ s, IsUnit (1 + p * s)) → 1 ≤ k → Formalism.UG.cT τ X * H + H * X = 0 → ∃ g X' D : Matrix n n R, Formalism.UG.cT τ g * H * g = H ∧ g = 1 + p ^ k • X' ∧ X' = X + p • D := by
  first | exact @GlobalTheory.CayleyUnit.cayley_unit | exact GlobalTheory.CayleyUnit.cayley_unit | (intros; apply GlobalTheory.CayleyUnit.cayley_unit <;> assumption)
end _root_.GlobalTheory.T
