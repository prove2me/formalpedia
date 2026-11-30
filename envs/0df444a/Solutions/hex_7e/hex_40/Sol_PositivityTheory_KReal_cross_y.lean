-- Prove2me | solution 1 for PositivityTheory.KReal.cross_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:44:02.978109+00:00
-- url     : https://prove2.me/submissions/e7731080-57e7-46d9-a5b1-6d66a4f34bd4

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_6c.hex_4c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CorePair
import Theorems.hex_3e.hex_68.Thm_PI_FJM_jointHarmonicsIffLaplacians
import Theorems.hex_a4.hex_c4.Thm_PI_FJM_leftOffDiagonalActionFormula
import Theorems.hex_4b.hex_51.Thm_PI_WFJM_jointHarmonicsIffLaplacians
import Theorems.hex_13.hex_19.Thm_PI_WFJM_leftOffDiagonalActionFormula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
namespace PositivityTheory.KReal
theorem _root_.solution {p q s : ℕ} {y : Pol p q 0 s} (hy : y ∈ Jset p q 0 s) (i : Fin p) (j : Fin q) :
    fockAct1 p q 0 s (Eab (.inl i) (.inr j)) y = 0 := by
  have h := ((PI.FJM.jointHarmonicsIffLaplacians p q 0 s y).1 hy).1 i j
  rw [PI.FJM.leftOffDiagonalActionFormula p q 0 s _ _ (by simp)]
  simp only [PI.FJM.rai1, PI.FJM.lapA, PI.FJM.dd, LinearMap.sum_apply, Fintype.sum_sum_type,
    Finset.univ_eq_empty, Finset.sum_empty, zero_add, Module.End.mul_apply, raiB, lowB, linePos] at h ⊢
  simp only [Bool.false_eq_true, if_false, if_true, LinearMap.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
  exact h
end PositivityTheory.KReal
