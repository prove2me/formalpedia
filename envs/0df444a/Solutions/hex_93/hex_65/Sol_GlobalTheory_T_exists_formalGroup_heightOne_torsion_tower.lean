-- Prove2me | solution 1 for GlobalTheory.T.exists_formalGroup_heightOne_torsion_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:42:24.144616+00:00
-- url     : https://prove2.me/submissions/1e3fb84e-c4a8-4346-8386-6ca43bdec2c5

import Mathlib
import Definitions.hex_a0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupHeightOneTorsionTower
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_b0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupHeightOneTorsionTowerStatement
import Theorems.hex_f3.hex_d1.Thm_GlobalTheory_ConvSer_exists_torsion_tower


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
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K] (p : ℕ) [Fact p.Prime] (F : FormalGroup K), Intg F.toPowerSeries → ‖PowerSeries.coeff p (nMul F p)‖ = 1 → (∀ k < p, ‖PowerSeries.coeff k (nMul F p)‖ < 1) → ∃ t : ℕ → K, (∀ n, ‖t n‖ < 1) ∧ t 0 = 0 ∧ t 1 ≠ 0 ∧ ∀ n, ev1 (nMul F p) (t (n + 1)) = t n := by
  first | exact @GlobalTheory.ConvSer.exists_torsion_tower | exact GlobalTheory.ConvSer.exists_torsion_tower | (intros; apply GlobalTheory.ConvSer.exists_torsion_tower <;> assumption)
end _root_.GlobalTheory.T
