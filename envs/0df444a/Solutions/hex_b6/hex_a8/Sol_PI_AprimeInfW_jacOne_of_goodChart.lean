-- Prove2me | solution 1 for PI.AprimeInfW.jacOne_of_goodChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:28:33.531211+00:00
-- url     : https://prove2.me/submissions/91ea4729-40d3-4a8c-bb46-7db3013309e1

import Mathlib
import Definitions.hex_d2.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqOneOfToHAFin
import Definitions.hex_d9.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UniInf
import Theorems.hex_7a.hex_a2.Thm_PI_AprimeInfW_unimodInf_holds
import Theorems.hex_c5.hex_57.Thm_PI_AprimeInfW_jacOne_of_good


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
theorem _root_.solution (hK : KPos) (hG : GoodChartEx) : JacOne :=
  jacOne_of_good hK unimodInf_holds hG
end PI.AprimeInfW
