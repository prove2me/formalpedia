-- Prove2me | solution 1 for GlobalTheory.BddAlg.small_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:21.701798+00:00
-- url     : https://prove2.me/submissions/80a87b3a-4a95-4897-9ab6-16e5f60aab75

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
omit [IsUltrametricDist K]
namespace GlobalTheory.BddAlg
theorem _root_.solution (i : σ) : Small (MvPowerSeries.X i : MvPowerSeries σ K) := by
  classical
  refine ⟨fun ν => ?_, by simp⟩
  rw [MvPowerSeries.coeff_X]
  split_ifs <;> simp
end GlobalTheory.BddAlg
