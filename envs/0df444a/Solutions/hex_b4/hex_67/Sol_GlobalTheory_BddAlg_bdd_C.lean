-- Prove2me | solution 1 for GlobalTheory.BddAlg.bdd_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:55:20.236818+00:00
-- url     : https://prove2.me/submissions/e4dd22da-2613-4db1-9762-87604fa65675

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
theorem _root_.solution (a : K) : Bdd (MvPowerSeries.C a : MvPowerSeries σ K) := ⟨_, le_C a⟩
end GlobalTheory.BddAlg
