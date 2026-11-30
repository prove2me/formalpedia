-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_blk_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:08.088373+00:00
-- url     : https://prove2.me/submissions/127c5801-7f62-480b-a904-e01d69ed14e2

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
variable {W : Type} [Fintype W] {m : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution {q : ℕ} (e : W → Matrix (Fin m) (Fin m) ℂ) (X Y : Fin q → Ix W m)
    (h : tp q (blk e) X Y ≠ 0) (i : Fin q) : (X i).1 = (Y i).1 := by
  by_contra hc
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [blk, hc]))
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
