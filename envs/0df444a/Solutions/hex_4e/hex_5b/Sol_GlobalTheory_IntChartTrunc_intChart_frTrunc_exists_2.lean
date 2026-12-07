-- Prove2me | solution 2 for GlobalTheory.IntChartTrunc.intChart_frTrunc_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:08:43.852057+00:00
-- url     : https://prove2.me/submissions/36ee93f8-09bb-4e24-843e-3241e38d3656

import Mathlib
import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_07.hex_16.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartSt
import Definitions.hex_b7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntChartFrTrunc
import Definitions.hex_ad.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralChartTransportToFramedPointStatement
import Definitions.hex_7b.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralChartsCompleteDvrStatement
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntChartFrTruncExists
import Theorems.hex_e9.hex_02.Thm_GlobalTheory_IntChartTrunc_exists_intChart_frTrunc
import Theorems.hex_30.hex_0c.Thm_GlobalTheory_T_integralChart_transport_to_framedPoint
import Theorems.hex_51.hex_05.Thm_GlobalTheory_T_integral_charts_complete_dvr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
namespace GlobalTheory.IntChartTrunc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), ∃ C : IntegralChartA3 Xo c T io y, FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT :=
  fun E _ _ _ H Dw l Xo c _ hstar T io y =>
    GlobalTheory.IntChartTrunc.exists_intChart_frTrunc GlobalTheory.T.integral_charts_complete_dvr E H Dw l Xo c hstar (GlobalTheory.T.integralChart_transport_to_framedPoint E H Dw l Xo c) T io y
end GlobalTheory.IntChartTrunc
