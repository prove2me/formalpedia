-- Prove2me | solution 1 for GlobalTheory.T.linearCombination_bijective_of_rankAtStalk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:38:18.567133+00:00
-- url     : https://prove2.me/submissions/2ea28aea-d0ed-4b45-9e23-dd0bd99ec4c7

import Mathlib
import Definitions.hex_09.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalk
import Mathlib
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
import Theorems.hex_e6.hex_3b.Thm_GlobalTheory_bijective_linearCombination_of_rankAtStalk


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
theorem _root_.solution : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (r : ℕ), (∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) → ∀ s : Fin r → M, Module.support R (M ⧸ Submodule.span R (Set.range s)) = ∅ → Function.Bijective (Fintype.linearCombination R s) := by
  first | (exact @GlobalTheory.bijective_linearCombination_of_rankAtStalk) | (exact GlobalTheory.bijective_linearCombination_of_rankAtStalk) | (intros; apply GlobalTheory.bijective_linearCombination_of_rankAtStalk  <;> assumption)
end _root_.GlobalTheory.T
