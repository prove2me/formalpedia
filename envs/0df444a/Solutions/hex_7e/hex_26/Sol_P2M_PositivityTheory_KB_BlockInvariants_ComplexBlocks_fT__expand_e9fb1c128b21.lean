-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__expand_e9fb1c128b21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:03:42.149781+00:00
-- url     : https://prove2.me/submissions/bd56f82e-70fd-4361-aff5-5c318ef65ab3

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_dc.hex_56.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_sum3
import Theorems.hex_95.hex_42.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_expand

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
variable {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (A : Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ)
    (Z : Fin q → InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) :
    fT' A (fun i => blk (Z i)) =
      ∑ κ : Fin q → K L N, (∏ i, lc (κ i) (blk (Z i))) * fT' A (fun i => blk fun w => mat (MH (κ i)) w) := by
  have h : ∀ (i : Fin q) (x y : Ix (InfinitePlace L) N),
      blk (Z i) x y = ∑ k : K L N, lc k (blk (Z i)) * blk (fun w => mat (MH k) w) x y := by
    intro i x y
    conv_lhs => rw [blk_expand (Z i)]
    simp [Matrix.sum_apply]
  unfold fT'
  simp only [h, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [sum3]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
