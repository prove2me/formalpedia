-- Prove2me | solution 1 for GlobalTheory.BddAlg.Le.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:55:04.433927+00:00
-- url     : https://prove2.me/submissions/e26494e1-e98b-4b12-b01a-6cb47ef18357

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.BddAlg
variable {K : Type} [NormedField K] [IsUltrametricDist K] {σ : Type}
namespace GlobalTheory.BddAlg
namespace Le
theorem _root_.solution {c d : ℝ} {S T : MvPowerSeries σ K} (h : Le c S) (h' : Le d T) :
    Le (max c d) (S - T) := fun ν => by
  rw [map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h ν) ?_)
  rw [norm_neg]; exact h' ν
end Le
end GlobalTheory.BddAlg
