-- Prove2me | solution 1 for GlobalTheory.TorKSField.toroidalForFanKS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T12:20:53.525404+00:00
-- url     : https://prove2.me/submissions/66a63999-d102-4f45-8fac-6844166823a0

import Mathlib
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFanKodairaSpencerOfRigidBoundaryChartsStatement
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanUnitaryDatumStatement
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalCompactificationFanLogKodairaSpencerIso
import Theorems.hex_84.hex_df.Thm_GlobalTheory_T_rigidBoundaryChartsForFan_unitaryDatum
import Theorems.hex_85.hex_70.Thm_GlobalTheory_T_toroidalFanKodairaSpencer_of_rigidBoundaryCharts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorKSField
namespace GlobalTheory.TorKSField
theorem _root_.solution : GlobalTheory.Published.ToroidalForFanKS :=
  GlobalTheory.T.toroidalFanKodairaSpencer_of_rigidBoundaryCharts GlobalTheory.T.rigidBoundaryChartsForFan_unitaryDatum
end GlobalTheory.TorKSField
