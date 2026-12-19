-- Prove2me | solution 1 for GlobalTheory.T.toroidal_system_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T18:17:00.199742+00:00
-- url     : https://prove2.me/submissions/c65f840b-d8d3-4080-b987-829549c179eb

import Mathlib
import Definitions.hex_00.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalSystemOfSiegel
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalSystemOfSiegelStatement
import Theorems.hex_b6.hex_28.Thm_GlobalTheory_TorRef_sysExSt_of_toroidal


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
theorem _root_.solution : GlobalTheory.Published.SiegelToroidalIntegral → GlobalTheory.Published.ToroidalChartsForFan → SysExSt := by
  first | exact @GlobalTheory.TorRef.sysExSt_of_toroidal | exact GlobalTheory.TorRef.sysExSt_of_toroidal | (intros; apply GlobalTheory.TorRef.sysExSt_of_toroidal <;> assumption)
end _root_.GlobalTheory.T
