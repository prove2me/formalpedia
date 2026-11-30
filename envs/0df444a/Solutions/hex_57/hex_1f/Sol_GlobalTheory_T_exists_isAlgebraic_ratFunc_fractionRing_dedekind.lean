-- Prove2me | solution 1 for GlobalTheory.T.exists_isAlgebraic_ratFunc_fractionRing_dedekind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:23:35.915393+00:00
-- url     : https://prove2.me/submissions/c6684373-99a4-4990-b094-d92a999d0bc7

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
import Mathlib
import Definitions.hex_4e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekindStatement
import Theorems.hex_54.hex_a5.Thm_GlobalTheory_FracAlgDedekind_exists_isAlgebraic_ratFunc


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
theorem _root_.solution : ∀ (k B : Type) [Field k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], ¬ IsField B → ∃ _ : Algebra (RatFunc k) (FractionRing B), Algebra.IsAlgebraic (RatFunc k) (FractionRing B) := by
  first | (exact @GlobalTheory.FracAlgDedekind.exists_isAlgebraic_ratFunc) | (exact GlobalTheory.FracAlgDedekind.exists_isAlgebraic_ratFunc) | (intros; apply GlobalTheory.FracAlgDedekind.exists_isAlgebraic_ratFunc  <;> assumption)
end _root_.GlobalTheory.T
