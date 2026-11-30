-- Prove2me | solution 1 for GlobalTheory.T.similitudePair_gram_inv_congruent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:26.051872+00:00
-- url     : https://prove2.me/submissions/f9b9d6c2-2d81-4409-bcb4-2df1e0dfcc86

import Mathlib
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Theorems.hex_87.hex_50.Thm_GlobalTheory_LKMid_Pair_gram_psi_inv_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (P : Pair G) (v : InfinitePlace G.F), ∃ Z : GL (Fin G.n) ℂ, (G.gram v * G.psi v ((P.β⁻¹ : G.Cˣ) : G.C)) = (Z : Matrix (Fin G.n) (Fin G.n) ℂ)ᴴ * G.gram v * (Z : Matrix (Fin G.n) (Fin G.n) ℂ) := by
  first | exact @GlobalTheory.LKMid.Pair.gram_psi_inv_congr | exact GlobalTheory.LKMid.Pair.gram_psi_inv_congr | (intros; apply GlobalTheory.LKMid.Pair.gram_psi_inv_congr <;> assumption)
end _root_.GlobalTheory.T
