-- Prove2me | solution 1 for HKOT23.BHH.blockDiagonalMatrix_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:05.203804+00:00
-- url     : https://prove2.me/submissions/a281513f-5a66-4edd-a4b1-39fcd9d67821

import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Mathlib
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem rectangularMatrixMap_apply {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) (x : EuclideanSpace ℂ J) :
    (rectangularMatrixMap B x).ofLp=B.mulVec x.ofLp := rfl













end HKOT23.BHH

end
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem blockDiagonalMatrix_apply {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (Y : I → Matrix K K ℂ) (x : EuclideanSpace ℂ (I × K)) (i : I) (k : K) :
    (rectangularMatrixMap (blockDiagonalMatrix Y) x).ofLp (i,k)=
      (Y i).mulVec (fun j => x.ofLp (i,j)) k := by
  simp only [rectangularMatrixMap_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    blockDiagonalMatrix,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]



end HKOT23.BHH

end
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (Y : I → Matrix K K ℂ) (C : ℝ) (hC : 0 ≤ C) (hY : ∀ i,‖Y i‖ ≤ C) :
    ‖HKOT23.BHH.blockDiagonalMatrix Y‖ ≤ C := by
  change ‖HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.blockDiagonalMatrix Y)‖ ≤ C
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hrow (i : I) : (∑ k : K,‖(Y i).mulVec (fun j => x.ofLp (i,j)) k‖^2) ≤
      C^2*(∑ j : K,‖x.ofLp (i,j)‖^2) := by
    let v : EuclideanSpace ℂ K := WithLp.toLp 2 (fun j => x.ofLp (i,j))
    have h := ((HKOT23.BHH.rectangularMatrixMap (Y i)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hY i) (norm_nonneg v))
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hs
    simpa only [EuclideanSpace.norm_sq_eq,HKOT23.BHH.rectangularMatrixMap_apply,v,WithLp.ofLp_toLp] using hs
  have hsq : ‖HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.blockDiagonalMatrix Y) x‖^2 ≤ C^2*‖x‖^2 := by
    calc
      _ = ∑ i : I,∑ k : K,‖(Y i).mulVec (fun j => x.ofLp (i,j)) k‖^2 := by
        rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [HKOT23.BHH.blockDiagonalMatrix_apply]
      _ ≤ ∑ i : I,C^2*(∑ j : K,‖x.ofLp (i,j)‖^2) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = C^2*‖x‖^2 := by
        rw [← Finset.mul_sum,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  have hCx : 0 ≤ C*‖x‖ := mul_nonneg hC (norm_nonneg _)
  nlinarith [norm_nonneg (HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.blockDiagonalMatrix Y) x)]
