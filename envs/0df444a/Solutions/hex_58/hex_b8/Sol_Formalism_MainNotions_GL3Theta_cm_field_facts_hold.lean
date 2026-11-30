-- Prove2me | solution 1 for Formalism.MainNotions.GL3Theta.cm_field_facts_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:12.75472+00:00
-- url     : https://prove2.me/submissions/33fd74d7-75ca-4fe8-8f01-8a2d7e5b6494

import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_ca.hex_ed.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_InducedCmType
import Theorems.hex_ae.hex_0a.Thm_Formalism_MainNotions_TaylorLogMetric_first_hypothesis_of_lifting
import Theorems.hex_20.hex_0b.Thm_Formalism_MainNotions_UnusedSlot33_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_f1.hex_dd.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_first_hypothesis_of_lifting
import Theorems.hex_61.hex_29.Thm_Formalism_MainNotions_flipTwoThree_first_hypothesis_of_lifting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Theta
open Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.GL3Theta
theorem _root_.solution (D : D7) : HostFieldConditions D :=
  Formalism.MainNotions.TaylorLogMetric.first_hypothesis_of_lifting D (Formalism.MainNotions.UnusedSlot33.ramification_two_and_conjugation_at_q_and_d D)
end Formalism.MainNotions.GL3Theta
