-- Prove2me | solution 1 for HKOT23.BHH.weightedFrame_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:31.662517+00:00
-- url     : https://prove2.me/submissions/f1ff80c3-00cc-42d1-8a46-fd1f0d05eefe

import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_9f.hex_03.Def_HKOT23Verified_HKOT23WeightedFrameNorm
import Mathlib
import Theorems.hex_95.hex_34.Thm_HKOT23_BHH_amplifyMatrix_norm_le
import Theorems.hex_ad.hex_54.Thm_HKOT23_BHH_blockDiagonalMatrix_norm_le
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH





theorem rectangularMatrixMap_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    rectangularMatrixMap (A*B)=rectangularMatrixMap A ∘L rectangularMatrixMap B := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm i

theorem rectangularMatrixMap_adjoint {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) : (rectangularMatrixMap B).adjoint=rectangularMatrixMap B.conjTranspose := by
  classical
  unfold rectangularMatrixMap
  rw [← LinearMap.adjoint_toContinuousLinearMap,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]









end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem amplify_mul_block_apply {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ) (x : I × K) (y : J × K) :
    (amplifyMatrix (K := K) B*blockDiagonalMatrix Y) x y=B x.1 y.1*Y y.1 x.2 y.2 := by
  classical
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,amplifyMatrix,blockDiagonalMatrix,
    ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.sum_ite_irrel,Finset.sum_const_zero]

theorem weightedFrame_factorization {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ) :
    amplifyMatrix (K := K) B*blockDiagonalMatrix Y*(amplifyMatrix (K := K) B).conjTranspose=
      weightedFrameMatrix B Y := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [amplify_mul_block_apply]
  simp only [Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,amplifyMatrix,apply_ite,star_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,weightedFrameMatrix]
  apply Finset.sum_congr rfl
  intro j _
  ring









end HKOT23.BHH

end
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (B : Matrix I J ℂ) (Y : J → Matrix K K ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hY : ∀ j,‖Y j‖ ≤ C) :
    ‖HKOT23.BHH.weightedFrameMatrix B Y‖ ≤ ‖HKOT23.BHH.rectangularMatrixMap B‖^2*C := by
  classical
  let F := HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.amplifyMatrix (K := K) B)
  let D := HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.blockDiagonalMatrix Y)
  have he : HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.weightedFrameMatrix B Y)=(F ∘L D) ∘L F.adjoint := by
    rw [← HKOT23.BHH.weightedFrame_factorization,HKOT23.BHH.rectangularMatrixMap_mul,HKOT23.BHH.rectangularMatrixMap_mul,
      ← HKOT23.BHH.rectangularMatrixMap_adjoint]
  have hF : ‖F‖ ≤ ‖HKOT23.BHH.rectangularMatrixMap B‖ := HKOT23.BHH.amplifyMatrix_norm_le (K := K) B
  have hD : ‖D‖ ≤ C := HKOT23.BHH.blockDiagonalMatrix_norm_le Y C hC hY
  change ‖HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.weightedFrameMatrix B Y)‖ ≤ _
  rw [he]
  calc
    _ ≤ (‖F‖*‖D‖)*‖F.adjoint‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = ‖F‖^2*‖D‖ := by rw [LinearIsometryEquiv.norm_map]; ring
    _ ≤ ‖HKOT23.BHH.rectangularMatrixMap B‖^2*C :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg F) hF 2) hD (norm_nonneg D) (sq_nonneg _)
