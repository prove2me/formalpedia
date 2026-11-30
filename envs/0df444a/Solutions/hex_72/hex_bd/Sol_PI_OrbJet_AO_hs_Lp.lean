-- Prove2me | solution 1 for PI.OrbJet.AO.hs_Lp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:22:24.267219+00:00
-- url     : https://prove2.me/submissions/fe0b4380-4020-49d4-a1ca-e47e1de63183

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv
import Theorems.hex_cc.hex_17.Thm_PI_OrbJet_AO_Lp_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.AO
open MvPowerSeries
variable (p : ℕ) [Fact p.Prime]
namespace PI.OrbJet.AO
theorem _root_.solution : PowerSeries.HasSubst (Lp p) := PowerSeries.HasSubst.of_constantCoeff_zero' (Lp_const p)
end PI.OrbJet.AO
