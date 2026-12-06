-- Prove2me | solution 1 for GlobalTheory.T.generic_rank_pushforward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:22:42.371309+00:00
-- url     : https://prove2.me/submissions/e6ea81c9-2164-4f52-a5f8-ba0be87402f2

import Mathlib
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforward
import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_07.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforwardStatement
import Theorems.hex_df.hex_3c.Thm_GlobalTheory_VB_genRank_pushforward_of_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.VB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T T' : Scheme.{0}) [IsIntegral T] [IsIntegral T'] (ρ : T' ⟶ T) (h : ρ (genericPoint T') ⤳ genericPoint T), (∀ V : T'.Opens, genericPoint T' ∈ V → ∃ U : T.Opens, genericPoint T ∈ U ∧ ρ ⁻¹ᵁ U ≤ V) → ∀ F : T'.Modules, genRank ((Scheme.Modules.pushforward ρ).obj F) = (letI := (T.presheaf.stalkSpecializes h ≫ ρ.stalkMap (genericPoint T')).hom.toAlgebra; Module.finrank T.functionField T'.functionField) * genRank F := by
  first | exact @GlobalTheory.VB.genRank_pushforward_of_generic | exact GlobalTheory.VB.genRank_pushforward_of_generic | (intros; apply GlobalTheory.VB.genRank_pushforward_of_generic <;> assumption)
end _root_.GlobalTheory.T
