-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_at_ring_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:07:19.241178+00:00
-- url     : https://prove2.me/submissions/b2e6e5ef-b34c-4612-a278-b7827251c349

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_34.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_crit_words
import Theorems.hex_c7.hex_31.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_first_clause_segment_rename
import Theorems.hex_30.hex_6c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_linear_independent
import Theorems.hex_5a.hex_1d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_saturated
import Theorems.hex_92.hex_5a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_sixth_clause
import Theorems.hex_90.hex_a9.Thm_Formalism_MainNotions_SelectionLemmas_space_criterion_clause


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (hA2 : ∀ (N n : ℕ) [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ),
      LinearIndependent O (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} =>
        Psi O x.1.1.mu x.1.2) ∧
      Submodule.span O {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi O P.mu I} =
        Pol O n B)
    (h3 : StandardBasisAllData O) (h3F : StandardBasisAllData (FF O)) (h4 : FourthClauseAtRing O) : SpaceStatementAtRing O := by
  intro n' r K _ _ _ F L₁ N₁ j m th o hV hK hm
  have h1 := first_clause_segment_rename (K := K) F j O h3 m th o
  have h2 := space_statement_linear_independent O hA2 n' r K F j
  exact ⟨h1, h2, space_statement_saturated O hA2 n' r K F j m th o h1 h2, h4 n' r K F L₁ N₁ j m th o hV hK hm,
    fun A G M hA hG hc ho => space_criterion_clause O n' r K F j m th o A G M hA hG hc ho,
    space_statement_sixth_clause O n' r K F j m th o h1
      (fun A G M hA hG hc ho => crit_words F j (FF O) h3F m th o A G M hA hG hc ho)⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
