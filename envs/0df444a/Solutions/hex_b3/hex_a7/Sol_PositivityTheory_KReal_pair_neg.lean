-- Prove2me | solution 1 for PositivityTheory.KReal.pair_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:44:07.563591+00:00
-- url     : https://prove2.me/submissions/11b9d9c8-d891-4921-a619-311074ff72ef

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_6c.hex_4c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CorePair
import Theorems.hex_2b.hex_9b.Thm_PositivityTheory_KReal_exists_blk
import Theorems.hex_9f.hex_6d.Thm_PositivityTheory_KReal_pair_of
import Theorems.hex_b9.hex_42.Thm_PositivityTheory_KReal_pad_r
import Theorems.hex_5d.hex_42.Thm_PositivityTheory_KReal_pad_nil_getD_zero
import Theorems.hex_e4.hex_53.Thm_PositivityTheory_KReal_pw_rep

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
theorem _root_.solution {p q r s n m : ℕ} (hq : q ≤ r) (hp : p ≤ s) (hn : 0 < n) (hm : 0 < m) (c0 : ℚ)
    (h1 : c0 = -m + cPair r s) (h2 : c0 = -n - cPair r s) : PairData p q r s (c0 : ℂ) := by
  refine pair_of c0 0 ((-(n : ℤ) : ℤ) : ℚ) ((-(m : ℤ) : ℤ) : ℚ) 0 ?_ ?_
    (exists_blk [] [] [] (List.replicate q (-(n : ℤ))) ?_ _ _ (pad_nil_getD_zero p) (pad_r q _))
    (exists_blk [] (List.replicate p (-(m : ℤ))) [] [] ?_ _ _ (pad_r p _) (pad_nil_getD_zero q))
  · simp only [cPair] at *; push_cast at *; linarith
  · simp only [cPair] at *; push_cast at *; linarith
  · refine ⟨by simp, by simp, by simp, ?_, by simp, by simp, by simp, pw_rep _ _, by simp, by simp,
      by simpa using hq, by simp⟩
    intro v hv; rw [List.eq_of_mem_replicate hv]; omega
  · refine ⟨by simp, by simp, ?_, by simp, by simp, pw_rep _ _, by simp, by simp, by simp, by simp,
      by simp, by simpa using hp⟩
    intro v hv; rw [List.eq_of_mem_replicate hv]; omega
end PositivityTheory.KReal
