-- Prove2me | solution 1 for GlobalTheory.T.dense_analytic_growth_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:13:16.270714+00:00
-- url     : https://prove2.me/submissions/26f206c6-a3f1-4584-be27-00405ed5056d

import Mathlib
import Definitions.hex_11.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartz
import Mathlib
import Definitions.hex_47.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseAnalyticGrowthSchwartzStatement
import Theorems.hex_2e.hex_86.Thm_GlobalTheory_ExpTypeDense_dense_expType


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
      Dense {φ : SchwartzMap W ℂ | HasCompactSupport (⇑φ)}) →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    Dense {ψ : SchwartzMap V ℂ | ∃ A ρ : ℝ, ∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j} := by
  first | exact @GlobalTheory.ExpTypeDense.dense_expType | exact GlobalTheory.ExpTypeDense.dense_expType | (intros; apply GlobalTheory.ExpTypeDense.dense_expType <;> assumption)
end _root_.GlobalTheory.T
