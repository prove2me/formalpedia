-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights.score_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:39:51.725457+00:00
-- url     : https://prove2.me/submissions/6a4b6cdd-eeb3-493e-ba7a-c57da61c94a6

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_cd.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicStandardTournament
import Theorems.hex_31.hex_ed.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_cyc_compare
import Theorems.hex_06.hex_2b.Thm_GlobalTheory_CompanionTheory_MultOne_ShortSecondWeights_three_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MultOne GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
theorem _root_.solution {t : Fin n → Fin n → ℝ} (h : IsT t) :
    ∑ c, (∑ b, t c b) ^ 2 ≤ ∑ c : Fin n, (∑ b : Fin n, t0 c b) ^ 2 := by
  have : 3 * ∑ c, (∑ b, t c b) ^ 2 ≤ 3 * ∑ c : Fin n, (∑ b : Fin n, t0 c b) ^ 2 := by
    rw [three_mul, three_mul]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => cyc_compare h a b c
  linarith
end GlobalTheory.CompanionTheory.MultOne.ShortSecondWeights
