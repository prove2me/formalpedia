-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_statementB_e0102c0e88a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:14:07.575755+00:00
-- url     : https://prove2.me/submissions/d20d5c4f-85db-4646-ae72-9999affbed77

import Mathlib
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_46.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsAmpleCountAlongMultiples
import Definitions.hex_31.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountDimZero
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
import Definitions.hex_9f.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountAlongMultiples
import Theorems.hex_12.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_big_50aadb052689
import Theorems.hex_d4.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Targets_NefCountAlongMultiples_le_arithmeticVolume_of_alongMultiples_b168be0dba31

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples
namespace GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples
theorem _root_.solution (hG2 : G2.Statement) (hAC : AmpleCountAlongMultiples.Statement)
    (hGD : GenDegGeomDeg.Statement) (hPk : PackingStatement) : G6.StatementB := by
  intro K _ ι _ Ω _ _ y D M P0 II hD hII har hb hM
  obtain ⟨-, Cp, hCp⟩ := hPk K ι Ω y D M (chartLat y M.a) har hb hM.semipos.1
    (fun τ _ hs' c hc' => isIntegral_algebraMap (x := (⟨_, hs' c hc'⟩ : chartRingZ y c)))
  exact le_arithmeticVolume_of_alongMultiples hCp fun ε hε => big hG2 hAC hGD hPk K ι Ω y D M P0 II hD hII har hb hM ε hε
end GroundTheory.Heights₂.Heights.Targets.NefCountAlongMultiples
