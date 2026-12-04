-- Prove2me | solution 1 for Formalism.L2.S.Pv.HaarSubS.stepSubG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:14:40.996751+00:00
-- url     : https://prove2.me/submissions/cf139696-11b6-45bf-bd1a-d91d3f6e61c2

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
import Theorems.hex_a0.hex_8e.Thm_Formalism_L2_S_Pv_HaarSubS_isHaarSub_SinfU
import Theorems.hex_2d.hex_0b.Thm_Formalism_L2_S_Pv_TauS_tauU_mul
import Theorems.hex_7e.hex_38.Thm_Formalism_L2_S_Pv_TauS_tauU_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.EnergyAbs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.HaarSubS
theorem _root_.solution (hD : SDecomp) (hN : MeasN) (hH : MeasH) (hF : FolnerS) (hQ : NuQSFinite) :
    Formalism.L2.SG.RealObj.EnergyInst.StepSubG := by
  intro D X u
  exact ⟨isHaarSub_SinfU hD hN hH X u, hF D X u, Formalism.L2.S.Pv.TauS.tauU_one (X := X) u,
    Formalism.L2.S.Pv.TauS.tauU_mul (X := X) u, hQ D X u⟩
end Formalism.L2.S.Pv.HaarSubS
