-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.mat_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:32.065144+00:00
-- url     : https://prove2.me/submissions/52ff407d-5fbf-453b-a0f6-a1ca3e60e93d

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_26.hex_28.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_sd1
import Theorems.hex_13.hex_3a.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_sd2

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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (z : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ∑ a, ∑ b, ∑ ε, (c1 ε * z a b + c2 ε * z b a) * Mm a b ε i j = z i j := by
  simp only [Fintype.sum_bool, c1, c2, Mm, of_apply, if_true, Bool.false_eq_true, if_false, mul_add, mul_sub,
    mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, sd1, sd2]
  ring_nf
  rw [Complex.I_sq]
  ring
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
