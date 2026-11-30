-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.decay_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:33.875987+00:00
-- url     : https://prove2.me/submissions/0a654fe6-a112-4bc8-b76e-aabf951dcf18

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
omit [IsUltrametricDist K]
namespace GlobalTheory.ConvSer.SubstSum
theorem _root_.solution {θ : ℝ} {S : MvPowerSeries τ K} (hS : Intg S)
    (hθ : ‖MvPowerSeries.constantCoeff S‖ ≤ θ) : Decay θ 1 S := by
  intro μ
  by_cases hμ : μ = 0
  · subst hμ
    rw [map_zero, Nat.sub_zero, pow_one, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hθ
  · have hd : μ.degree ≠ 0 := (Finsupp.degree_eq_zero_iff μ).not.2 hμ
    have : 1 - μ.degree = 0 := by omega
    rw [this, pow_zero]
    exact hS μ
end GlobalTheory.ConvSer.SubstSum
