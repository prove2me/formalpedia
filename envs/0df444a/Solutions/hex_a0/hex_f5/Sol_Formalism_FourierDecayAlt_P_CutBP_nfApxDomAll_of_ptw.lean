-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfApxDomAll_of_ptw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:43:58.973015+00:00
-- url     : https://prove2.me/submissions/331bbc03-36e2-4b1b-b9ba-b1563a72fab3

import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
import Definitions.hex_bd.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDomThQ
import Definitions.hex_f1.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2OperatorBoundHolds
import Definitions.hex_73.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DominatedL2TruncationBoundHolds
import Theorems.hex_c0.hex_39.Thm_Formalism_FourierDecayAlt_P_CutBP_dominated_L2_truncation_bound_holds
import Theorems.hex_81.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_domination_at_zero_holds
import Theorems.hex_4d.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutBP_nfApxDomAll_of_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hP : NFDomPtw) : NFApxDomAll := nfApxDomAll_of_cut domination_at_zero_holds hP dominated_L2_truncation_bound_holds
end Formalism.FourierDecayAlt.P.CutBP
