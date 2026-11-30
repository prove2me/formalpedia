-- Prove2me | solution 1 for PI.VolStabW.lbInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:31:38.512335+00:00
-- url     : https://prove2.me/submissions/e051a874-8a05-4c6b-9819-6d3989db888e

import Mathlib
import Definitions.hex_3e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensPos
import Definitions.hex_f6.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LBSubm
import Definitions.hex_67.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensInfAll
import Definitions.hex_1e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensInfSS
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_ArchPosHolds
import Theorems.hex_26.hex_e5.Thm_PI_VolStabW_lbInf_of
import Theorems.hex_70.hex_0b.Thm_PI_VolStabW_coordInf_of
import Theorems.hex_cd.hex_91.Thm_PI_VolStabW_freeSurj_of
import Theorems.hex_f0.hex_4f.Thm_PI_VolStabW_quadCoord_holds
import Theorems.hex_e9.hex_14.Thm_PI_VolStabW_semisimpleTens_holds
import Theorems.hex_65.hex_cb.Thm_PI_VolStabW_submLB_holds
import Theorems.hex_95.hex_14.Thm_PI_VolStabW_tensR_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal
namespace PI.VolStabW
theorem _root_.solution : LBInf :=
  lbInf_of (coordInf_of quadCoord_holds tensR_holds (freeSurj_of semisimpleTens_holds))
    submLB_holds
end PI.VolStabW
