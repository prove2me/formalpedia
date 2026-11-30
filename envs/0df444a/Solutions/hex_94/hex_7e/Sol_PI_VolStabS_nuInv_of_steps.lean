-- Prove2me | solution 1 for PI.VolStabS.nuInv_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:11:12.554723+00:00
-- url     : https://prove2.me/submissions/0ff929fc-e6dd-4d8c-93a6-5496f6ca0286

import Mathlib
import Definitions.hex_93.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PullLocSt
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Definitions.hex_8f.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProd
import Definitions.hex_5b.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoFibInv
import Theorems.hex_aa.hex_2e.Thm_PI_VolStabS_fibInvInf_of
import Theorems.hex_bd.hex_95.Thm_PI_VolStabS_fibInvV_of
import Theorems.hex_5c.hex_d1.Thm_PI_VolStabS_gramPres_holds
import Theorems.hex_0f.hex_6c.Thm_PI_VolStabS_nuInv_of_loc
import Theorems.hex_8d.hex_ca.Thm_PI_VolStabS_pullLoc_of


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
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution (hD : DetAdm) (hC : CompG) (hP : FibPin) (hMI : MuInvInf) (hMV : MuInvV) :
    NuInv :=
  nuInv_of_loc gramPres_holds (pullLoc_of hC (fibInvInf_of hP hMI) (fibInvV_of hP hMV)) hD
end PI.VolStabS
