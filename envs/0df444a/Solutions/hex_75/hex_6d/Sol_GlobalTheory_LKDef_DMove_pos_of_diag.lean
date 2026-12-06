-- Prove2me | solution 1 for GlobalTheory.LKDef.DMove.pos_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:57:43.904983+00:00
-- url     : https://prove2.me/submissions/0f7ce0b3-d936-46d0-b226-a85e007b196c

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveMarkOfIrreducible
import Definitions.hex_ef.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
import Definitions.hex_f0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallyRealEvenNegPlacesLocalNormStatement
import Definitions.hex_00.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldConjExtendsOfAdjoinAbsSqStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicUnitCarryingFormToNormMultipleStatement
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivialOverRealsOfGramCongruentStatement
import Definitions.hex_2c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvaluStatement
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalSignOfPositiveEigenvectorOnePositiveStatement
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEqStatement
import Definitions.hex_34.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZeroStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedSimilitudePairMinpolyRootsNormSqEqStatement
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
import Definitions.hex_21.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMoveDefiniteSimilitudePairMarked
import Theorems.hex_67.hex_e0.Thm_GlobalTheory_LKDef_DMove_quad_conj
import Theorems.hex_8a.hex_98.Thm_GlobalTheory_LKDef_DMove_quad_diag
import Theorems.hex_8c.hex_78.Thm_GlobalTheory_LKDef_DMove_gl_mulVec_ne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.DMove
open GlobalTheory.LKMid.MoveMark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.LKDef.DMove
theorem _root_.solution {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (Z : GL (Fin n) ℂ) (r : Fin n → ℝ)
    (hZ : (Z : Matrix (Fin n) (Fin n) ℂ)ᴴ * H * (Z : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun i => (r i : ℂ)))
    (hr : ∀ i, 0 < r i) (x : Fin n → ℂ) (hx : x ≠ 0) : 0 < (star x ⬝ᵥ (H *ᵥ x)).re := by
  set y := ((Z⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x with hy
  have hxy : x = (Z : Matrix (Fin n) (Fin n) ℂ) *ᵥ y := by
    rw [hy, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hy0 : y ≠ 0 := gl_mulVec_ne _ _ hx
  rw [hxy, quad_conj, hZ, quad_diag]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hy0
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hr i).le (Complex.normSq_nonneg _))
    ⟨k, Finset.mem_univ _, mul_pos (hr k) (Complex.normSq_pos.2 hk)⟩
end GlobalTheory.LKDef.DMove
