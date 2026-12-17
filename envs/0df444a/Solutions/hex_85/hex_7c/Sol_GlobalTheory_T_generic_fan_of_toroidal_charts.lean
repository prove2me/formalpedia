-- Prove2me | solution 1 for GlobalTheory.T.generic_fan_of_toroidal_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:46:17.348623+00:00
-- url     : https://prove2.me/submissions/09ea354c-249d-4240-af12-42b2f9d800c3

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFanOfToroidalCharts
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_06.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFanOfToroidalChartsStatement
import Theorems.hex_92.hex_e1.Thm_GlobalTheory_GenFan_genFanSt_of_toroidalCharts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TorRef GlobalTheory.ShFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.ToroidalChartsForFan → GenFanSt := by
  first | exact @GlobalTheory.GenFan.genFanSt_of_toroidalCharts | exact GlobalTheory.GenFan.genFanSt_of_toroidalCharts | (intros; apply GlobalTheory.GenFan.genFanSt_of_toroidalCharts <;> assumption)
end _root_.GlobalTheory.T
