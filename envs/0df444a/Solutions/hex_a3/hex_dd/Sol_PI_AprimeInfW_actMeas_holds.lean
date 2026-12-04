-- Prove2me | solution 1 for PI.AprimeInfW.actMeas_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:50:48.357464+00:00
-- url     : https://prove2.me/submissions/64ee609c-b7e0-47c5-86aa-1fe08e14f8eb

import Mathlib
import Definitions.hex_74.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfAction
import Definitions.hex_7e.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfFibres
import Theorems.hex_5a.hex_88.Thm_PI_AprimeInfW_act_continuous
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of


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
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution : ActMeas := by
  intro D X Z
  have : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  have : BorelSpace (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) := ⟨rfl⟩
  exact (act_continuous X Z).measurable
end PI.AprimeInfW
