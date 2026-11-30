-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ComplexBlocks.f_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:10:27.216247+00:00
-- url     : https://prove2.me/submissions/533ac113-0c12-433c-ae94-117c9f70ee91

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_f8.hex_8e.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_herm_decomp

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
theorem _root_.solution (f : ContinuousMultilinearMap ℝ (fun _ : Fin q => HS L N) ℝ) (Y : Fin q → HS L N) :
    f Y = ∑ κ : Fin q → K L N, (∏ i, coef (κ i) (Y i)) * f (fun i => MH (κ i)) := by
  have : f Y = f (fun i => ∑ k : K L N, coef k (Y i) • MH k) := congrArg f (funext fun i => herm_decomp (Y i))
  rw [this, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
