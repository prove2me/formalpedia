-- Prove2me | solution 1 for P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_open__351f91bb6171
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:02.898775+00:00
-- url     : https://prove2.me/submissions/d455319d-e44d-4b7e-a857-4d093a8e3acc

import Definitions.hex_30.hex_4d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerbB
import Definitions.hex_5c.hex_5d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpChartOf
import Definitions.hex_c8.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpActOf
import Definitions.hex_8c.hex_94.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTiePf
import Definitions.hex_e5.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpUniqChart
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Definitions.hex_a5.hex_3a.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EvalSinglePointId
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
import Definitions.hex_67.hex_84.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PsiCover
import Definitions.hex_b1.hex_52.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_HarmInvPf
import Definitions.hex_ed.hex_7c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndAll
import Theorems.hex_f3.hex_ff.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_chartIndep2_of_open
import Theorems.hex_40.hex_db.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_killAddVal_of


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
open ReciprocityTheory.ChartRestriction.G.Out NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hGauge : ExpGaugeOfSt) (hPsi : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : Host E), PsiCoverSt H) (hGlob : GlobalFnsSt) (hFix : FrTruncFixSt) (hInv : HarmInvSt) : ChartIndepSt2 :=
  chartIndep2_of_open hGauge (killAddVal_of hPsi) hGlob hFix hInv
end Formalism.MainNotions.ModuliIntegralCharts.H1
