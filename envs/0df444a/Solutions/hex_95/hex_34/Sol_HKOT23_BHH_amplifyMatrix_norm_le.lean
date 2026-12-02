-- Prove2me | solution 1 for HKOT23.BHH.amplifyMatrix_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:22.964985+00:00
-- url     : https://prove2.me/submissions/069a33d7-5b77-42c2-8ec7-afb2e19ae531

import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Mathlib
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH



theorem rectangularMatrixMap_apply {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℂ) (x : EuclideanSpace ℂ J) :
    (rectangularMatrixMap B x).ofLp=B.mulVec x.ofLp := rfl









theorem amplifyMatrix_apply {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (B : Matrix I J ℂ) (x : EuclideanSpace ℂ (J × K)) (i : I) (k : K) :
    (rectangularMatrixMap (amplifyMatrix B) x).ofLp (i,k)=
      B.mulVec (fun j => x.ofLp (j,k)) i := by
  simp only [rectangularMatrixMap_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    amplifyMatrix,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]



end HKOT23.BHH

end
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (B : Matrix I J ℂ) :
    ‖HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.amplifyMatrix (K := K) B)‖ ≤ ‖HKOT23.BHH.rectangularMatrixMap B‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let C := ‖HKOT23.BHH.rectangularMatrixMap B‖
  have hcol (k : K) : (∑ i : I,‖B.mulVec (fun j => x.ofLp (j,k)) i‖^2) ≤
      C^2*(∑ j : J,‖x.ofLp (j,k)‖^2) := by
    let v : EuclideanSpace ℂ J := WithLp.toLp 2 (fun j => x.ofLp (j,k))
    have h := (HKOT23.BHH.rectangularMatrixMap B).le_opNorm v
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hs
    simpa only [EuclideanSpace.norm_sq_eq,HKOT23.BHH.rectangularMatrixMap_apply,v,WithLp.ofLp_toLp,C] using hs
  have hsq : ‖HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.amplifyMatrix (K := K) B) x‖^2 ≤ C^2*‖x‖^2 := by
    calc
      _ = ∑ k : K,∑ i : I,‖B.mulVec (fun j => x.ofLp (j,k)) i‖^2 := by
        rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        rw [HKOT23.BHH.amplifyMatrix_apply]
      _ ≤ ∑ k : K,C^2*(∑ j : J,‖x.ofLp (j,k)‖^2) := Finset.sum_le_sum (fun k _ => hcol k)
      _ = C^2*‖x‖^2 := by
        rw [← Finset.mul_sum,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
  have hC : 0 ≤ C := norm_nonneg _
  have hCx : 0 ≤ C*‖x‖ := mul_nonneg hC (norm_nonneg _)
  nlinarith [norm_nonneg (HKOT23.BHH.rectangularMatrixMap (HKOT23.BHH.amplifyMatrix (K := K) B) x)]
