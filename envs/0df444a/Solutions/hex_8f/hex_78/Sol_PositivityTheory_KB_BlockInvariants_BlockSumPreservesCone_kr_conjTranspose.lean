-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone.kr_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:26:05.402957+00:00
-- url     : https://prove2.me/submissions/60df6f84-6c86-4257-aca1-cdee4ceefdd3

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone
theorem _root_.solution (d : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (kr d A)ᴴ = kr d Aᴴ := by
  ext i j
  simp only [kr, reindex_apply, conjTranspose_apply, submatrix_apply, kroneckerMap_apply, one_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
end PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone
