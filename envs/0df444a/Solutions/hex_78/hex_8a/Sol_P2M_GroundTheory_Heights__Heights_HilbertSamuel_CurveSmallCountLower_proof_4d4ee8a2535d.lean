-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurveSmallCountLower_proof_4d4ee8a2535d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:44:28.335496+00:00
-- url     : https://prove2.me/submissions/c0aeb608-7b80-4f86-9abd-d71780f074ba

import Mathlib
import Definitions.hex_09.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurveSmallCountLower
import Definitions.hex_8e.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveCountLower
import Definitions.hex_eb.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurveSmallCountLower
import Theorems.hex_06.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurveSmallCountLower_statement_iff_92bd88a59254
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_2e.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityPointsSum_holds_proof_b23824763472
import Theorems.hex_41.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveCountLower_proof_a46ee6d6c6cf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace CurveSmallCountLower
theorem _root_.solution (hD : Targets.CurveDegreeVert.Statement) (hV : Targets.CurveVertIndex.Statement)
    (hL : Targets.CurveIndexLinear.Statement) (hN : Targets.CurveBoxCount.Statement) :
    CurveSmallCountLower.Statement :=
  CurveSmallCountLower.statement_iff.mpr (Targets.CurveCountLower.proof hD hV hL hN)
end CurveSmallCountLower
end GroundTheory.Heights₂.Heights.HilbertSamuel
