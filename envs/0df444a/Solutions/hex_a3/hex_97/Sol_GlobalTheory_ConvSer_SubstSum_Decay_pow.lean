-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.Decay.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:09:36.817751+00:00
-- url     : https://prove2.me/submissions/68eb1ba6-9b24-4ac2-8205-485fca250944

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
import Theorems.hex_43.hex_ff.Thm_GlobalTheory_ConvSer_SubstSum_decay_one
import Theorems.hex_27.hex_6e.Thm_GlobalTheory_ConvSer_SubstSum_Decay_mul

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
namespace GlobalTheory.ConvSer.SubstSum
namespace Decay
theorem _root_.solution {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {S : MvPowerSeries τ K}
    (hS : Decay θ 1 S) (n : ℕ) : Decay θ n (S ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact decay_one θ
  | succ n ih => rw [pow_succ]; exact ih.mul h0 h1 hS
end Decay
end GlobalTheory.ConvSer.SubstSum
