-- Prove2me | solution 1 for PI.VolStabS.nuNeZero_of_route
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:36:41.086408+00:00
-- url     : https://prove2.me/submissions/8f104d61-cb1b-4017-a62a-7ac3bf2e55d7

import Mathlib
import Definitions.hex_2b.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNePos
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_04.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeFin
import Theorems.hex_b4.hex_55.Thm_PI_VolStabS_thetaFin_of
import Theorems.hex_d6.hex_5b.Thm_PI_VolStabS_nuNeZero_of_fin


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Set
open scoped TensorProduct ENNReal Pointwise
namespace PI.VolStabS
theorem _root_.solution (hLam : LamEx) (hFV : FinVolStab) (hIS : InvStab) (hAC : AdmCpt)
    (hFD : ExFDStab) (hS : SWeqOm) (hW : Witt) (hI : InvInv) (hMO : MeasOrb) (hMG : MeasGrp)
    (hTN : TestNear) : NuNeZero :=
  nuNeZero_of_fin (thetaFin_of hLam hFV hIS hAC hFD hW hI hMO hMG) hS hW hI hMO hMG hTN
end PI.VolStabS
