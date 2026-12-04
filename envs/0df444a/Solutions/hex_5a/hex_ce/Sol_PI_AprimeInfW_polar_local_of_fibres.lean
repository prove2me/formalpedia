-- Prove2me | solution 1 for PI.AprimeInfW.polar_local_of_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:20:31.964125+00:00
-- url     : https://prove2.me/submissions/81b1e6f7-d791-4e75-a58d-f00efe5c5516

import Mathlib
import Definitions.hex_74.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfAction
import Definitions.hex_7e.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarLocalOfFibres
import Theorems.hex_a3.hex_dd.Thm_PI_AprimeInfW_actMeas_holds
import Theorems.hex_1a.hex_4d.Thm_PI_AprimeInfW_polar_local_of_action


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
theorem _root_.solution (hK : KPos) (hG : GramMeas) (h1 : FibOrbAt) (h2 : PushCont) (h4 : JacOneC) : PolarLoc :=
  polar_local_of_action hK hG actMeas_holds h1 h2 h4
end PI.AprimeInfW
