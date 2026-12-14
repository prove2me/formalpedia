-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.cerf_qubit
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-14T02:06:03.940482+00:00
-- url     : https://prove2.me/submissions/58e04f36-6733-4dad-bf33-4a66d8783897

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open QAlgorithms.Papers.Independent.Dependency50.P12 (sigma)
open QAlgorithms.Papers.Independent.Information100.P22 (bell)
namespace CerfProof

/-- A fixed real rotation on the two-dimensional program plane, with identity
on its orthogonal complement. Computational order is 00,01,10,11. -/
def prepare (v x : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun p q =>
  if p=(0,0) then
    if q=(0,0) then ((1+2*v)/3 : ℝ)
    else if q=(0,1) then ((v-1)/3-x : ℝ)
    else if q=(1,1) then ((v-1)/3+x : ℝ) else 0
  else if p=(0,1) then
    if q=(0,0) then ((v-1)/3+x : ℝ)
    else if q=(0,1) then ((1+2*v)/3 : ℝ)
    else if q=(1,1) then (-(v-1)/3+x : ℝ) else 0
  else if p=(1,0) then if q=(1,0) then 1 else 0
  else
    if q=(0,0) then ((v-1)/3-x : ℝ)
    else if q=(0,1) then (-(v-1)/3-x : ℝ)
    else if q=(1,1) then ((1+2*v)/3 : ℝ) else 0

theorem prepare_isometry (v x : ℝ) (h : v^2+3*x^2=1) :
    (prepare v x)ᴴ * prepare v x=1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> apply Complex.ext <;>
    norm_num [prepare, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, map_ofNat] <;> nlinarith [h]

/-- Preparing the ancillary pair does not depend on the unknown input. -/
theorem prepare_program (v x : ℝ) :
    WithLp.toLp 2 ((prepare v x).mulVec (bell (Fin 2))) = program 2 (v-x) (2*x) := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [prepare, program, bell, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;> ring

theorem prepare_tensor (v x : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    (Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (prepare v x)).mulVec
      (tensorVec psi (bell (Fin 2))) = tensorVec psi (program 2 (v-x) (2*x)) := by
  have hh :
      (Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (prepare v x)).mulVec
        (tensorVec psi (bell (Fin 2))) =
      tensorVec psi (WithLp.toLp 2 ((prepare v x).mulVec (bell (Fin 2)))) := by
    ext ⟨i,j,k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, Fin.sum_univ_two]
      <;> ring
  rw [hh, prepare_program]

/-- The distributor is a permutation of the eight computational states. -/
theorem processor_isometry : (distributor 2)ᴴ * distributor 2 = 1 := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;> fin_cases n <;>
    norm_num [distributor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.ext_iff, -Fin.val_eq_zero_iff] <;> decide

/-- The processor identity holds for signed real program coefficients. -/
theorem processor_output (a b : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    distributorOutput a b psi = asymmetricOutput a b psi := by
  ext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [distributorOutput, asymmetricOutput, distributor, program, tensorVec,
      bell, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.ext_iff, -Fin.val_eq_zero_iff, -Real.sqrt_div, -Real.sqrt_div',
      -Real.sqrt_inv, -one_div] <;> ring

/-- Cerf's compact ambient operator has the required action on the input plane. -/
theorem ambient_action (v x : ℝ) (psi : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2 ((cerfQubit v x).mulVec (tensorVec psi (bell (Fin 2)))) =
      asymmetricOutput (v-x) (2*x) psi := by
  ext ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cerfQubit, onFirstTwo, sigma, QAlgorithms.QubitChannels.sigma,
      pauliX, pauliY, pauliZ, asymmetricOutput, tensorVec, bell,
      Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.one_apply, Fin.ext_iff, -Fin.val_eq_zero_iff, -Real.sqrt_div,
      -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;> ring

end CerfProof
end QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P40
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Information100.P22 (bell)

theorem solution (v x : ℝ) (h : v ^ 2 + 3 * x ^ 2 = 1) :
    ∃ U : Matrix.unitaryGroup (Triple 2) ℂ, ∀ psi : EuclideanSpace ℂ (Fin 2),
      WithLp.toLp 2 ((U : Matrix (Triple 2) (Triple 2) ℂ).mulVec (tensorVec psi (bell (Fin 2)))) =
        asymmetricOutput (v - x) (2 * x) psi ∧
      WithLp.toLp 2 ((cerfQubit v x).mulVec (tensorVec psi (bell (Fin 2)))) =
        asymmetricOutput (v - x) (2 * x) psi := by
  let P : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    ⟨CerfProof.prepare v x, Matrix.mem_unitaryGroup_iff'.mpr (CerfProof.prepare_isometry v x h)⟩
  let D : Matrix.unitaryGroup (Triple 2) ℂ :=
    ⟨distributor 2, Matrix.mem_unitaryGroup_iff'.mpr CerfProof.processor_isometry⟩
  let L : Matrix.unitaryGroup (Triple 2) ℂ :=
    ⟨Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix _ _ ℂ),
      Matrix.kronecker_mem_unitary (one_mem _) P.property⟩
  refine ⟨D*L, ?_⟩
  intro psi
  refine ⟨?_, CerfProof.ambient_action v x psi⟩
  change WithLp.toLp 2 (((distributor 2) *
    Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (CerfProof.prepare v x)).mulVec
    (tensorVec psi (bell (Fin 2)))) = _
  rw [← Matrix.mulVec_mulVec, CerfProof.prepare_tensor]
  exact CerfProof.processor_output (v-x) (2*x) psi
