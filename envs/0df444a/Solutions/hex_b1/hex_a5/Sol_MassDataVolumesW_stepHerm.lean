-- Prove2me | solution 1 for MassDataVolumesW.stepHerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:30.764999+00:00
-- url     : https://prove2.me/submissions/11bc73e2-c243-474e-b0c4-c21151a55784

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_51.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepGramH
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataVolumesW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace MassDataVolumesW
theorem _root_.solution : StepHerm := by
  intro D X
  exact ⟨fun i j => congrFun (congrFun X.B.I.J_herm i) j, X.B.I.J_det⟩
end MassDataVolumesW
