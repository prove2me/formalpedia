-- Prove2me | solution 2 for PI.AprimeInfW.constTest_of_polar_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:31.556231+00:00
-- url     : https://prove2.me/submissions/d05f03bf-2e10-4207-a895-ed50015f690d

import Mathlib
import Definitions.hex_09.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstSm
import Definitions.hex_82.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstPush
import Theorems.hex_01.hex_61.Thm_PI_AprimeInfW_pushCont_of
import Theorems.hex_97.hex_cb.Thm_PI_AprimeInfW_constTest_of_polar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hP : PolarLoc) (hY : FrameIndependentAtInfinity) (hPr : ProperOrb) : ConstTest :=
  constTest_of_polar hP (pushCont_of hY hPr)
end PI.AprimeInfW
