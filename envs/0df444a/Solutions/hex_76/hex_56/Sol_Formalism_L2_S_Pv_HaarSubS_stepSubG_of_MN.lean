-- Prove2me | solution 1 for Formalism.L2.S.Pv.HaarSubS.stepSubG_of_MN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:06.642271+00:00
-- url     : https://prove2.me/submissions/757a0532-b08d-4bde-aaec-5e1aee7b5f66

import Mathlib
import Definitions.hex_35.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerJ2
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
import Definitions.hex_a2.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSH
import Definitions.hex_7f.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSD
import Definitions.hex_08.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSF
import Theorems.hex_26.hex_67.Thm_Formalism_L2_S_Pv_HaarSubS_folner_of_haar
import Theorems.hex_a0.hex_8e.Thm_Formalism_L2_S_Pv_HaarSubS_isHaarSub_SinfU
import Theorems.hex_87.hex_8f.Thm_Formalism_L2_S_Pv_HaarSubS_measH_of
import Theorems.hex_0b.hex_cb.Thm_Formalism_L2_S_Pv_HaarSubS_sDecomp_holds
import Theorems.hex_78.hex_df.Thm_Formalism_L2_S_Pv_HaarSubS_stepSubG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.Pf.WFL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.HaarSubS
theorem _root_.solution (hN : MeasN) (hQ : NuQSFinite) : Formalism.L2.SG.RealObj.EnergyInst.StepSubG := by
  exact stepSubG_of sDecomp_holds hN (measH_of sDecomp_holds)
    (fun D X u => folner_of_haar X u (isHaarSub_SinfU sDecomp_holds hN (measH_of sDecomp_holds) X u)) hQ
end Formalism.L2.S.Pv.HaarSubS
