-- Prove2me | solution 1 for PI.AprimeInfW.constTest_of_polar_proper
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:08.084578+00:00
-- url     : https://prove2.me/submissions/e4e26de0-650d-4d78-9e47-b5498e14b775

import Mathlib
import Definitions.hex_09.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstSm
import Definitions.hex_82.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstPush
import Theorems.hex_97.hex_cb.Thm_PI_AprimeInfW_constTest_of_polar
import Theorems.hex_01.hex_61.Thm_PI_AprimeInfW_pushCont_of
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
theorem solution (hP : PolarLoc) (hY : FrameIndependentAtInfinity) (hPr : ProperOrb) : ConstTest := by
  exact constTest_of_polar hP (pushCont_of hY hPr)
