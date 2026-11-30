-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:09.842934+00:00
-- url     : https://prove2.me/submissions/112efd8b-07fe-4852-9cd1-b9a646d63f7d

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {ι : Type} [Fintype ι] {q : ℕ}
omit [Fintype ι]
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution [DecidableEq ι] : tp q (1 : Matrix ι ι ℂ) = 1 := by
  ext I J
  simp only [tp, of_apply, one_apply]
  by_cases h : I = J
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ J i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
