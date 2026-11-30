-- Prove2me | solution 1 for PI.VolStabSW.nuInv_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:23:27.074489+00:00
-- url     : https://prove2.me/submissions/351a0af3-e21d-4c85-8c6d-a988d40e41e6

import Mathlib
import Definitions.hex_ca.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_PullLocSt
import Definitions.hex_36.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoGram
import Definitions.hex_5a.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_RestrProd
import Definitions.hex_b8.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoFibInv
import Theorems.hex_a1.hex_bd.Thm_PI_VolStabSW_fibInvInf_of
import Theorems.hex_2d.hex_84.Thm_PI_VolStabSW_fibInvV_of
import Theorems.hex_3c.hex_90.Thm_PI_VolStabSW_gramPres_holds
import Theorems.hex_07.hex_1b.Thm_PI_VolStabSW_nuInv_of_loc
import Theorems.hex_fb.hex_91.Thm_PI_VolStabSW_pullLoc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct
namespace PI.VolStabSW
theorem _root_.solution (hD : DetAdm) (hC : CompG) (hP : FibPin) (hMI : MuInvInf) (hMV : MuInvV) :
    NuInv :=
  nuInv_of_loc gramPres_holds (pullLoc_of hC (fibInvInf_of hP hMI) (fibInvV_of hP hMV)) hD
end PI.VolStabSW
