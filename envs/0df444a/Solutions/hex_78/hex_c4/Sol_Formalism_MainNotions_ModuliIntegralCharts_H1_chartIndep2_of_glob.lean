-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.chartIndep2_of_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:59:09.850825+00:00
-- url     : https://prove2.me/submissions/92ef4bf6-5e60-4921-b2ab-13833620de30

import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Definitions.hex_8a.hex_1e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFixAsm
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_98.hex_ed.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGauge
import Definitions.hex_cf.hex_65.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndTop
import Theorems.hex_31.hex_de.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_gauge_glob
import Theorems.hex_3c.hex_5a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGauge_expGaugeOf_of
import Theorems.hex_8f.hex_56.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_expActOf_of
import Theorems.hex_0f.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_linEigSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open NumberField
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hGlob : ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt) : ChartIndepSt2 :=
  chartIndep2_of_gauge_glob (ExpGauge.expGaugeOf_of (expActOf_of linEigSt_holds)) hGlob
end Formalism.MainNotions.ModuliIntegralCharts.H1
