-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.pair_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:00:14.069037+00:00
-- url     : https://prove2.me/submissions/a2924b3c-3a5f-4365-81cb-60c59237dde8

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_5c.hex_2e.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_pair_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution (v : Fin n → ℤ) (T : Finset (Fin n × Fin n)) (hT : T ⊆ prs n) :
    ∑ a, v a * score T a ≤ ∑ p ∈ prs n, max (v p.1) (v p.2) := by
  rw [pair_sum v T hT]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
end GlobalTheory.CompanionTheory.CoefId.Unique
