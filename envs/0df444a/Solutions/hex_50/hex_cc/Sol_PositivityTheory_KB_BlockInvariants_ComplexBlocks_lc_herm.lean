-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.lc_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:44.362676+00:00
-- url     : https://prove2.me/submissions/633a86bf-b3e1-482e-a5b6-b87ce357f4e7

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_fd.hex_a6.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_lc_eq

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
theorem _root_.solution (k : K L N) (Y : HS L N) : lc k (blk fun w => mat Y w) = (coef k Y : ℂ) := by
  rw [lc_eq]
  have hY : mat Y k.1 k.2.2.1 k.2.1 = star (mat Y k.1 k.2.1 k.2.2.1) := ((mat_herm Y k.1).apply _ _).symm
  simp only [blk, of_apply, if_true, hY, coef, c1, c2]
  apply Complex.ext <;> cases k.2.2.2 <;> simp <;> ring
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
