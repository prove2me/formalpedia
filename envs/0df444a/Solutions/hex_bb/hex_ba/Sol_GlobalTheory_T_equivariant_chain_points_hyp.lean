-- Prove2me | solution 1 for GlobalTheory.T.equivariant_chain_points_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T16:33:10.286609+00:00
-- url     : https://prove2.me/submissions/340174a6-9ce4-4ad3-8b14-8c0edfb738da

import Mathlib
import Definitions.hex_a0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantChainPointsHyp
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_e2.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantChainPointsHypStatement
import Theorems.hex_2c.hex_81.Thm_GlobalTheory_ChainPts_eqChainSt_of_groupAllSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.CovHt.HypothesesH → GlobalTheory.Published.PrismaticDieudonnePerfd → GlobalTheory.GroupBplus.GroupAllSt → GlobalTheory.ChainPts.EqChainSt := by
  first | exact @GlobalTheory.ChainPts.eqChainSt_of_groupAllSt | exact GlobalTheory.ChainPts.eqChainSt_of_groupAllSt | (intros; apply GlobalTheory.ChainPts.eqChainSt_of_groupAllSt <;> assumption)
end _root_.GlobalTheory.T
