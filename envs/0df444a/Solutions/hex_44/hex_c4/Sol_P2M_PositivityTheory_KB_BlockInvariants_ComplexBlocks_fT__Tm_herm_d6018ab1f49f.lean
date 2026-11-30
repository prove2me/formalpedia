-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_herm_d6018ab1f49f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:18:17.633297+00:00
-- url     : https://prove2.me/submissions/56b2ad92-ce7b-4bb2-b0bc-65b323bcc8c6

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_50.hex_cc.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_lc_herm
import Theorems.hex_bd.hex_bf.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_f_expand
import Theorems.hex_01.hex_47.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__Tm_c0b5a9626047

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
    fT' (Tm f) (fun i => blk fun w => mat (Y i) w) = (f Y : ℂ) := by
  rw [fT'_Tm, f_expand f Y]
  simp only [lc_herm]
  push_cast
  rfl
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
