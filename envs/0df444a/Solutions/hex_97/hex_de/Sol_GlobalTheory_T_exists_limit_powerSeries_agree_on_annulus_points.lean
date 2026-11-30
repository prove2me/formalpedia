-- Prove2me | solution 1 for GlobalTheory.T.exists_limit_powerSeries_agree_on_annulus_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:21:25.712224+00:00
-- url     : https://prove2.me/submissions/117ac7bf-5252-4366-8bc7-968e2139070d

import Mathlib
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLimitPowerSeriesAgreeOnAnnulusPoints
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_c8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLimitPowerSeriesAgreeOnAnnulusPointsStatement
import Theorems.hex_c5.hex_7c.Thm_GlobalTheory_ConvSer_exists_limit_of_agree_on_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (G : ℕ → Finset K) (r : ℝ), 0 < r → r ≤ 1 → Monotone G → (∀ n, ∀ x ∈ G n, r ≤ ‖x‖ ∧ ‖x‖ < 1) → Filter.Tendsto (fun n => ∏ x ∈ G n, ‖x‖) Filter.atTop (nhds 0) → ∀ g : ℕ → PowerSeries K, (∀ n, Intg (g n)) → (∀ n, ∀ x ∈ G n, ev1 (g (n + 1)) x = ev1 (g n) x) → ∃ f : PowerSeries K, Intg f ∧ (∀ k, Filter.Tendsto (fun n => PowerSeries.coeff k (g n)) Filter.atTop (nhds (PowerSeries.coeff k f))) ∧ ∀ n, ∀ x ∈ G n, ev1 f x = ev1 (g n) x := by
  first | exact @GlobalTheory.ConvSer.exists_limit_of_agree_on_points | exact GlobalTheory.ConvSer.exists_limit_of_agree_on_points | (intros; apply GlobalTheory.ConvSer.exists_limit_of_agree_on_points <;> assumption)
end _root_.GlobalTheory.T
