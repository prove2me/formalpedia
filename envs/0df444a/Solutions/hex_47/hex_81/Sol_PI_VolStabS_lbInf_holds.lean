-- Prove2me | solution 1 for PI.VolStabS.lbInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:04:09.58123+00:00
-- url     : https://prove2.me/submissions/bd75b6e7-6bb7-4323-90a0-9c3b53b120f6

import Mathlib
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_a8.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LBSubm
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Definitions.hex_db.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ArchPosHolds
import Theorems.hex_f1.hex_ce.Thm_PI_VolStabS_lbInf_of
import Theorems.hex_cf.hex_bb.Thm_PI_VolStabS_coordInf_of
import Theorems.hex_63.hex_ae.Thm_PI_VolStabS_freeSurj_of
import Theorems.hex_7b.hex_3d.Thm_PI_VolStabS_quadCoord_holds
import Theorems.hex_3b.hex_9b.Thm_PI_VolStabS_semisimpleTens_holds
import Theorems.hex_42.hex_4f.Thm_PI_VolStabS_submLB_holds
import Theorems.hex_bb.hex_80.Thm_PI_VolStabS_tensR_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal
namespace PI.VolStabS
theorem _root_.solution : LBInf :=
  lbInf_of (coordInf_of quadCoord_holds tensR_holds (freeSurj_of semisimpleTens_holds))
    submLB_holds
end PI.VolStabS
