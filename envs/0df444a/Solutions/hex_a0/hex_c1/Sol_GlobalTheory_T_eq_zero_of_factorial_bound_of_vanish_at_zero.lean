-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_factorial_bound_of_vanish_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:45:03.879375+00:00
-- url     : https://prove2.me/submissions/d25f27f8-cd03-4381-8282-34707b5add5f

import Mathlib
import Definitions.hex_ad.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBound
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfFactorialBoundStatement
import Theorems.hex_28.hex_4d.Thm_GlobalTheory_FactorialJet_eq_zero_of_factorial_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℕ → ℝ → E) (C ρ : ℝ), 0 ≤ C → 0 < ρ → (∀ k t, HasDerivAt (g k) (g (k + 1) t) t) → (∀ k t, ‖g k t‖ ≤ C * ρ ^ k * (k.factorial : ℝ)) → (∀ k, g k 0 = 0) → ∀ k t, g k t = 0 := by
  first | exact @GlobalTheory.FactorialJet.eq_zero_of_factorial_bound | exact GlobalTheory.FactorialJet.eq_zero_of_factorial_bound | (intros; apply GlobalTheory.FactorialJet.eq_zero_of_factorial_bound <;> assumption)
end _root_.GlobalTheory.T
