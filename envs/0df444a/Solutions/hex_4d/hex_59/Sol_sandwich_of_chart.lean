-- Prove2me | solution 1 for sandwich_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T05:34:17.113708+00:00
-- url     : https://prove2.me/submissions/396bfaa4-54be-42d9-86af-a81efbae3e7c

import Definitions.hex_02.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SandwichOfOfCharts
import Definitions.hex_e3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_UnrealifyRL
import Definitions.hex_a7.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_ChartZeroEqOneOfLongWeylSq
import Definitions.hex_1d.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SideAUnrealifyRL
import Definitions.hex_67.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SideBUnrealifyRL
import Definitions.hex_03.hex_d3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SwSandwichOf
import Theorems.hex_de.hex_98.Thm_PI_SwSandwichOfWork_chartBwd
import Theorems.hex_3f.hex_41.Thm_PI_SwSandwichOfWork_chartFwd
import Theorems.hex_a4.hex_45.Thm_PI_SwSandwichOfWork_logG
import Theorems.hex_5a.hex_b7.Thm_PI_SwSandwichOfWork_normRL
import Theorems.hex_c2.hex_cd.Thm_PI_SwSandwichOfWork_sandwichOf_of_charts
import Theorems.hex_2b.hex_e1.Thm_PI_SwSandwichOfWork_sideA
import Theorems.hex_94.hex_08.Thm_PI_SwSandwichOfWork_sideB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SwSand.SandwichOf :=
  PI.SwSandwichOfWork.sandwichOf_of_charts PI.SwSandwichOfWork.normRL PI.SwSandwichOfWork.logG
    PI.SwSandwichOfWork.chartFwd PI.SwSandwichOfWork.chartBwd PI.SwSandwichOfWork.sideB
    PI.SwSandwichOfWork.sideA
