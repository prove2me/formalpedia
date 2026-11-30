-- Prove2me | solution 1 for GlobalTheory.T.cm_even_theta_series_chart_coeff_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:37:07.226743+00:00
-- url     : https://prove2.me/submissions/55a30612-2360-45aa-ba78-01e12fb36bd4

import Mathlib
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegral
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEvenThetaSeriesChartCoeffIntegralStatement
import Theorems.hex_e5.hex_e1.Thm_GlobalTheory_MomOne_theta_series_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ : ℂ → ℂ), d.Prime → d % 16 = 7 → Split d q → IsOK d M.L → M.MChart ω → IsTh d θ → Bd 1 (hat M.ι (C ω * logS) θ) := by
  first | exact @GlobalTheory.MomOne.theta_series_integral | exact GlobalTheory.MomOne.theta_series_integral | (intros; apply GlobalTheory.MomOne.theta_series_integral <;> assumption)
end _root_.GlobalTheory.T
