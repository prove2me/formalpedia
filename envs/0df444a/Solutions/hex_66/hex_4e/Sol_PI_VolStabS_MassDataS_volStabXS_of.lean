-- Prove2me | solution 1 for PI.VolStabS.MassDataS.volStabXS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:49:50.19279+00:00
-- url     : https://prove2.me/submissions/64857385-bfc3-4203-8170-db48a0007818

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_f7.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Assembly
import Definitions.hex_4d.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_InVolumesAtOfSWW
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Theorems.hex_f7.hex_ce.Thm_MassDataVolumesW_stepCM
import Theorems.hex_b1.hex_a5.Thm_MassDataVolumesW_stepHerm
import Theorems.hex_f3.hex_3f.Thm_PI_VolStabS_Assembly_volStabFromSW_holds
import Theorems.hex_98.hex_81.Thm_PI_VolStabW_Assembly_volStabFromSW_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.MassDataS
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes
  Formalism.L2.SG.Measures Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MeasureTheory MassDataVolumesW
namespace PI.VolStabS.MassDataS
theorem _root_.solution (hSW : SWXS) : ∀ {D : D7} (X : HidaSetting D),
    Formalism.L2.SG.Pf.NcWeil.VolStabW X.B.I.F X.B.I.E X.B.I.cm.sig X.B.I.n X.B.I.J := fun X =>
  PI.VolStabS.Assembly.volStabFromSW_holds _ _ _ (stepCM X) _ _ (stepHerm X) (hSW X).1 (hSW X).2
end PI.VolStabS.MassDataS
