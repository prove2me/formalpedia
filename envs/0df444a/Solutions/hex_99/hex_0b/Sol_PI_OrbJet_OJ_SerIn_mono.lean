-- Prove2me | solution 1 for PI.OrbJet.OJ.SerIn.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:16:03.794672+00:00
-- url     : https://prove2.me/submissions/64dd2ca0-b68f-49da-a656-866c9e654407

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul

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
open PI PI.OrbJet PI.OrbJet.OJ
variable {σ K : Type*} [CommSemiring K]
namespace PI.OrbJet.OJ
namespace SerIn
theorem _root_.solution {S S' : Set σ} (h : S ⊆ S') {T : MvPowerSeries σ K} (hT : SerIn S T) :
    SerIn S' T := fun ν hν v hv => h (hT ν hν v hv)
end SerIn
end PI.OrbJet.OJ
