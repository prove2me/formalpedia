-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.blk_MH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:03.860308+00:00
-- url     : https://prove2.me/submissions/ec6e975d-955b-42b3-a827-db44c6edc4de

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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (k : K L N) (x y : Ix (InfinitePlace L) N) :
    blk (fun w => mat (MH k) w) x y = if x.1 = y.1 ∧ x.1 = k.1 then Mm k.2.1 k.2.2.1 k.2.2.2 x.2 y.2 else 0 := by
  simp only [blk, MH, mat_mkHS, of_apply]
  by_cases h : x.1 = y.1
  · rw [if_pos h]
    by_cases h' : x.1 = k.1
    · rw [if_pos h', if_pos ⟨h, h'⟩]
    · rw [if_neg h', if_neg (fun hh => h' hh.2)]; rfl
  · rw [if_neg h, if_neg (fun hh => h hh.1)]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
