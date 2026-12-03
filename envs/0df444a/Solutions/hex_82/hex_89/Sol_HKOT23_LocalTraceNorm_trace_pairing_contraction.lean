-- Prove2me | solution 1 for HKOT23.LocalTraceNorm.trace_pairing_contraction
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:56.887796+00:00
-- url     : https://prove2.me/submissions/12942d62-8cdc-4db9-aa99-5379cd7d41d6

import Definitions.hex_65.hex_15.Def_HKOT23Verified_HKOT23MatrixAmplification
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_2d.hex_74.Thm_HKOT23_LocalTraceNorm_trace_in_eigenbasis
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
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.LocalTraceNorm



theorem traceNorm_sqrt_eigenvalues {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) :
    WildeQIT.traceNorm X=∑ i,Real.sqrt
      ((Matrix.posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues i) := by
  let H := X.conjTranspose*X
  let hH : H.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  unfold WildeQIT.traceNorm
  rw [CFC.sqrt_eq_real_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg,
    cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),hH.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [Matrix.trace,Function.comp_def,Complex.re_sum]

theorem norm_on_gram_eigenvector {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (i : I) :
    let hH := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
    ‖(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) X (hH.eigenvectorBasis i)‖=
      Real.sqrt (hH.eigenvalues i) := by
  let hH := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  let v := hH.eigenvectorBasis i
  let T := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) X
  have he : (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) (X.conjTranspose*X) v=
      (hH.eigenvalues i:ℂ) • v := by
    ext j
    exact congrFun (hH.mulVec_eigenvectorBasis i) j
  have hstar : T.adjoint ∘L T=
      (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) (X.conjTranspose*X) := by
    change (BHH.rectangularMatrixMap X).adjoint ∘L BHH.rectangularMatrixMap X=
      BHH.rectangularMatrixMap (X.conjTranspose*X)
    rw [BHH.rectangularMatrixMap_adjoint,← BHH.rectangularMatrixMap_mul]
  have hn := T.apply_norm_sq_eq_inner_adjoint_left v
  rw [hstar,he] at hn
  have hv : inner ℂ v v=1 := by
    rw [inner_self_eq_norm_sq_to_K,hH.eigenvectorBasis.norm_eq_one i]
    norm_num
  simp only [inner_smul_left,hv,mul_one] at hn
  norm_num [RCLike.ofReal_eq_complex_ofReal] at hn
  change ‖T v‖=Real.sqrt (hH.eigenvalues i)
  rw [← hn,Real.sqrt_sq (norm_nonneg _)]



end HKOT23.LocalTraceNorm

end
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.LocalTraceNorm
end HKOT23.LocalTraceNorm
open HKOT23.LocalTraceNorm

theorem solution {I : Type} [Fintype I] [DecidableEq I]
    (X S : Matrix I I ℂ) (hS : ‖S‖ ≤ 1) :
    ‖(X*S).trace‖ ≤ WildeQIT.traceNorm X := by
  let hH := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  let T := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
  rw [Matrix.trace_mul_comm,HKOT23.LocalTraceNorm.trace_in_eigenbasis (S*X) (X.conjTranspose*X) hH,
    HKOT23.LocalTraceNorm.traceNorm_sqrt_eigenvalues]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hv := hH.eigenvectorBasis.norm_eq_one i
  have hsx : ‖T S (T X (hH.eigenvectorBasis i))‖ ≤ ‖T X (hH.eigenvectorBasis i)‖ := by
    have hST : ‖T S‖ ≤ 1 := by
      change ‖(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) S‖ ≤ 1
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact hS
    exact ((T S).le_opNorm _).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hST
        (norm_nonneg (T X (hH.eigenvectorBasis i)))))
  have he : T (S*X) (hH.eigenvectorBasis i)=T S (T X (hH.eigenvectorBasis i)) := by
    rw [map_mul]
    rfl
  calc
    _ ≤ ‖hH.eigenvectorBasis i‖*‖T (S*X) (hH.eigenvectorBasis i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖T X (hH.eigenvectorBasis i)‖ := by rw [hv,one_mul,he]; exact hsx
    _ = _ := HKOT23.LocalTraceNorm.norm_on_gram_eigenvector X i
