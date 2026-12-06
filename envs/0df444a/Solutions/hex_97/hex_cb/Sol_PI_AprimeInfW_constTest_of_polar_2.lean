-- Prove2me | solution 2 for PI.AprimeInfW.constTest_of_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:54:21.170656+00:00
-- url     : https://prove2.me/submissions/0569fed3-588f-45a9-8195-304c1bcb33e6

import Mathlib
import Definitions.hex_b6.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstCut
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushLF
import Definitions.hex_09.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstSm
import Theorems.hex_6d.hex_63.Thm_PI_AprimeInfW_kPos_holds
import Theorems.hex_90.hex_2e.Thm_PI_AprimeInfW_orbMeas_holds
import Theorems.hex_e5.hex_c8.Thm_PI_AprimeInfW_hermLF_holds
import Theorems.hex_a8.hex_22.Thm_PI_AprimeInfW_gramMeas_holds
import Theorems.hex_12.hex_9b.Thm_PI_AprimeInfW_constTest_of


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
theorem _root_.solution (hP : PolarLoc) (hC : PushCont) : ConstTest :=
  constTest_of gramMeas_holds orbMeas_holds kPos_holds hP hC hermLF_holds
end PI.AprimeInfW
