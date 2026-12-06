-- Prove2me | solution 2 for PI.AprimeInfW.constTest_of_polar_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:52.154486+00:00
-- url     : https://prove2.me/submissions/525c93d8-bfa5-43e2-b4e9-1a3cc35b76fa

import Mathlib
import Definitions.hex_2e.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperOne
import Definitions.hex_ff.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HaarUniqInfHolds
import Definitions.hex_35.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_OrbMSectMul
import Definitions.hex_09.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperW
import Theorems.hex_94.hex_9a.Thm_PI_AprimeInfW_properOne_of
import Theorems.hex_dd.hex_bc.Thm_PI_AprimeInfW_constTest_of_polar_one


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
open MeasureTheory Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hP : PolarLoc) (hW : WittInf) (hH : MassDataMassesW.HinfCompact) (hI : InvNbhd) :
    ConstTest :=
  constTest_of_polar_one hP (properOne_of hW hH) hI
end PI.AprimeInfW
