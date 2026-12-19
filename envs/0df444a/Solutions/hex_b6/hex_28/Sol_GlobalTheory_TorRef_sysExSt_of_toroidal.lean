-- Prove2me | solution 1 for GlobalTheory.TorRef.sysExSt_of_toroidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T18:11:41.260746+00:00
-- url     : https://prove2.me/submissions/3c9a2b85-8ee4-4c5b-9328-2d8401fa0ffb

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b6.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ToroidalChartsForFan_6a43ab9cb065e27d
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPolEx
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolExStOfPublished
import Definitions.hex_00.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalSystemOfSiegel
import Theorems.hex_bd.hex_85.Thm_GlobalTheory_TorRef_polExSt_of_siegel_of_fan
import Theorems.hex_2d.hex_35.Thm_GlobalTheory_TorRef_sysEx_of_polEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam GlobalTheory.TorRef
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution (hSieg : GlobalTheory.Published.SiegelToroidalIntegral)
    (hFan : GlobalTheory.Published.ToroidalChartsForFan) : SysExSt :=
  sysEx_of_polEx (polExSt_of_siegel_of_fan hSieg hFan)
end GlobalTheory.TorRef
