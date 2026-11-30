-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.rat_succAbove_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:41:19.220548+00:00
-- url     : https://prove2.me/submissions/303816b3-54ff-4684-9bd3-50ebb16ab8e1

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution {m : ℕ} (x : Fin (m + 2) → G) (j : Fin (m + 1)) :
    rat (x ∘ j.succ.succAbove) = Fin.contractNth j (· * ·) (rat x) := by
  funext i
  simp only [Function.comp_apply, rat, Fin.contractNth]
  by_cases h1 : (i : ℕ) < j
  · rw [if_pos h1, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] <;> omega),
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] <;> omega)]
    simp only [Fin.succ_castSucc]
  · by_cases h2 : (i : ℕ) = j
    · rw [if_neg h1, if_pos h2, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] <;> omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] <;> omega)]
      simp only [Fin.succ_castSucc, mul_assoc, mul_inv_cancel_left]
    · rw [if_neg h1, if_neg h2, Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] <;> omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def] <;> omega)]
      simp only [Fin.succ_castSucc]
end PositivityTheory.KB.SimplicialChains
