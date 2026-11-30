-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_statement_of_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:19:56.546237+00:00
-- url     : https://prove2.me/submissions/61eee7ae-e029-4978-aff3-f9f972f10d58

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_14.hex_5a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_iff_forall_dvr
import Theorems.hex_ac.hex_ef.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_at_ring_of_basis
import Theorems.hex_04.hex_c1.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_last_inequality_clause_of_lemma
import Theorems.hex_06.hex_5c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_fourth_clause_of_lemmas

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hA2 : HyperplaneRank D) (hA3 : DefiniteRankOne D) (hB1 : RotatedSumBound D) (hB3 : ConclusionB3 D) :
    Formalism.MainNotions.SelectionLemmas.NestedTypeBound D := by
  rw [space_statement_iff_forall_dvr]
  intro p _ O _ _ _ S
  have h3 : StandardBasisAllData O := fun N n _ LL B th M => (hA3 p O S N n LL B th M).1
  have h3F : StandardBasisAllData (FF O) := fun N n _ LL B th M => (hA3 p O S N n LL B th M).2
  exact space_statement_at_ring_of_basis O (fun N n _ LL B => hA2 O N n LL B) h3 h3F (fourth_clause_of_lemmas D hB1 O h3 (last_inequality_clause_of_lemma D hB3 p O S))
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
