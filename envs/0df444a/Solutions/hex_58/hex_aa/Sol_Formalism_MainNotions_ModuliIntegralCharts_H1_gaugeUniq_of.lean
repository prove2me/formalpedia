-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.gaugeUniq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T14:28:30.462379+00:00
-- url     : https://prove2.me/submissions/c361bf7d-1d51-44e2-98e2-905f0907c92e

import Definitions.hex_1d.hex_ca.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqD
import Definitions.hex_56.hex_53.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeExpPow
import Definitions.hex_94.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeRatio
import Definitions.hex_5f.hex_04.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqPf
import Theorems.hex_ae.hex_a8.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GaugeR_gaugeUniq_of__2db4fcf18649
import Theorems.hex_35.hex_c0.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GaugeR_exp_pow_mul_exp_neg
import Theorems.hex_40.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_TB_GRPf_gaugeRatio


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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB
attribute [local instance] Over.cartesianMonoidalCategory
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (hB : BetaUniqSt) : GaugeUniqSt :=
  GaugeR.gaugeUniq_of' hB GRPf.gaugeRatio fun _ _ _ _ q hq k => GaugeR.exp_pow_mul_exp_neg q hq k
end Formalism.MainNotions.ModuliIntegralCharts.H1
