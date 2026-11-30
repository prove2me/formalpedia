-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.stabiliser_family_of_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:55.466537+00:00
-- url     : https://prove2.me/submissions/f554f6f3-c1cb-4cd2-89f1-78628c178ede

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_c0.hex_50.Thm_Formalism_MainNotions_flipTwoThree_stabiliser_family_of_column_lemma
import Theorems.hex_36.hex_cf.Thm_Formalism_MainNotions_GlobalTheoryTheory_levels_pro_g_along_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C₄ C₅ C3 : ℝ) (h : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅)
    (h24 : StandardLattice.FamilyPartFour Fm C3) : flipTwoThree.admF3 Fm :=
  flipTwoThree.stabiliser_family_of_column_lemma Fm C₄ C₅ h (levels_pro_g_along_family Fm C3 h24)
end _root_.Formalism.MainNotions.flipTwoThree
end Formalism.MainNotions.GlobalTheoryTheory
