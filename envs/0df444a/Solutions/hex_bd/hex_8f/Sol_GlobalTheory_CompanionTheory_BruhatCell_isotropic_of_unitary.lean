-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BruhatCell.isotropic_of_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:02:11.815928+00:00
-- url     : https://prove2.me/submissions/60068961-5a51-4f86-9fc0-12bc1ed361c2

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_9d.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBlockMatrixTwoByTwoFinEq
import Definitions.hex_6f.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanRangeComplementTransformStatement
import Definitions.hex_93.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SameSpanTransferMatricesStatement
import Definitions.hex_e2.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockSolutionExistsStatement
import Definitions.hex_b1.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBruhatDecomposition
import Theorems.hex_fb.hex_65.Thm_GlobalTheory_CompanionTheory_BruhatCell_inv_block_of_unitary
import Theorems.hex_0b.hex_f0.Thm_GlobalTheory_CompanionTheory_BruhatCell_blockMatrixTwoByTwoFin_injective
import Theorems.hex_8b.hex_70.Thm_GlobalTheory_CompanionTheory_BruhatCell_block_matrix_one
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_CompanionTheory_BruhatCell_isUnit_det_of_unitary
import Theorems.hex_78.hex_c0.Thm_GlobalTheory_CompanionTheory_BruhatCell_submatrix_fromBlocks_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatCell
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.BruhatCell
theorem _root_.solution (σ : K →+* K) {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) K}
    (h : IsUnitary σ (Jm K n) (blk4 A B C D)) : C * cT σ D = D * cT σ C := by
  have h1 : blk4 A B C D * (blk4 A B C D)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_det_of_unitary σ h)
  rw [inv_block_of_unitary σ h, submatrix_fromBlocks_mul, ← block_matrix_one] at h1
  have := (blockMatrixTwoByTwoFin_injective h1).2.2.1
  rw [Matrix.mul_neg, ← sub_eq_add_neg, sub_eq_zero] at this
  exact this
end GlobalTheory.CompanionTheory.BruhatCell
