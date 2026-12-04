-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.isStrictPullbackBlowupSeq_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:43:00.444479+00:00
-- url     : https://prove2.me/submissions/c802ec26-0daf-4028-b241-f63242811745

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_fe.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_StrictPullbackBlowupSeq
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_4c.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_ConcatComparisonMap
import Theorems.hex_bb.hex_67.Thm_FunctorialResolution_EmbeddedResolution_StrictPullbackBlowupSeq_isStrictPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X' X : Scheme.{u}} {g : X' ⟶ X} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : StrictPullbackBlowupSeq g s'.toSequenceOfBlowups s.toSequenceOfBlowups)
    (D' : StrictPullbackBlowupSeq D.lastMap t'.toSequenceOfBlowups t.toSequenceOfBlowups) :
    IsStrictPullbackBlowupSeq g (s'.append t').toSequenceOfBlowups (s.append t).toSequenceOfBlowups :=
  (StrictPullbackBlowupSeq.concat s t s' t' D D').isStrictPullback
end FunctorialResolution.EmbeddedResolution
