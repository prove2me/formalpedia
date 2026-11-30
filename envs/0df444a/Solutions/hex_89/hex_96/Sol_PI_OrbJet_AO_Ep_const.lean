-- Prove2me | solution 1 for PI.OrbJet.AO.Ep_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:18:47.878981+00:00
-- url     : https://prove2.me/submissions/b2d0dc97-3936-4f03-aef6-f39e66a1512c

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_df.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_ExpSum
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitJetLogarithm_LogInv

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
theorem _root_.solution : PowerSeries.constantCoeff (Ep p) = 0 := PowerSeries.constantCoeff_substInv _
end PI.OrbJet.AO
