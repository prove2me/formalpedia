-- Prove2me | solution 1 for GlobalTheory.GradedLine.sum_eq_sum_Ioi_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:04:22.109723+00:00
-- url     : https://prove2.me/submissions/876a0457-1bba-43b6-996b-222c1f0bee2d

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
namespace GlobalTheory.GradedLine
theorem _root_.solution {n : ℕ} (f : Fin n → ℂ) (i : Fin n) (hf : ∀ l, l < i → f l = 0) :
    ∑ l, f l = ∑ l ∈ Finset.Ioi i, f l + f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => i < l), Finset.filter_lt_eq_Ioi]
  congr 1
  refine Finset.sum_eq_single i (fun l hl hli => hf l ?_) (fun h => absurd (by simp) h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hl
  exact lt_of_le_of_ne hl hli
end GlobalTheory.GradedLine
