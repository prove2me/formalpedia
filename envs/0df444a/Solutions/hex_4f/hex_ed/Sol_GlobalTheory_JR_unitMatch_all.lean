-- Prove2me | solution 1 for GlobalTheory.JR.unitMatch_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:12.991084+00:00
-- url     : https://prove2.me/submissions/b6d46971-bc11-438d-be19-e644892ef92e

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_69.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchOfWeilRepQuadraticStatement
import Definitions.hex_c0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRepresentationQuadraticFieldExistsStatement
import Definitions.hex_73.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchAllRanks
import Theorems.hex_76.hex_1f.Thm_GlobalTheory_T_jacquetRallisUnitMatch_of_weilRep_quadratic
import Theorems.hex_fe.hex_79.Thm_GlobalTheory_T_weilRepresentation_quadraticField_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR
namespace GlobalTheory.JR
theorem _root_.solution : ∀ r, UnitMatch r :=
  GlobalTheory.T.jacquetRallisUnitMatch_of_weilRep_quadratic GlobalTheory.T.weilRepresentation_quadraticField_exists
end GlobalTheory.JR
