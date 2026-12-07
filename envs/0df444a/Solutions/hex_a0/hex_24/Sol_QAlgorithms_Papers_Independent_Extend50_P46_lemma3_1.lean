-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P46.lemma3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:45:46.131199+00:00
-- url     : https://prove2.me/submissions/56179166-e2e9-490c-8ffc-9cf30ed730c4

import Definitions.hex_7a.hex_2d.Def_QAlgorithms_Papers_Independent_Extend50_P46

noncomputable section

open MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder

namespace QAlgorithms.Papers.Independent.Extend50.P46

attribute [local instance] Classical.propDecidable Classical.decEq

variable {n : ℕ}

lemma L38_trace_re {A B : Matrix (Qubits n) (Qubits n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  exact Complex.conj_eq_iff_re.mp h

lemma L38_repr (Q : HermitianBasis n) (X : Matrix (Qubits n) (Qubits n) ℂ) (j : Fin (4 ^ n)) :
    Q.basis.repr X j = (Q.basis j * X).trace := by
  have h : (Q.basis j * ∑ i, Q.basis.repr X i • Q.basis i).trace = Q.basis.repr X j := by
    simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Q.orthogonal, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [Q.basis.sum_repr X] at h
  exact h.symm

lemma L38_expand (Q : HermitianBasis n) {X : Matrix (Qubits n) (Qubits n) ℂ}
    (hX : X.IsHermitian) : X = ∑ i, ((coeff Q X i : ℝ) : ℂ) • Q.basis i := by
  conv_lhs => rw [← Q.basis.sum_repr X]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L38_repr, coeff, L38_trace_re (Q.hermitian i) hX]

lemma L38_true (Q : HermitianBasis n)
    (N : {F : (Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℂ] (Matrix (Qubits n) (Qubits n) ℂ) // IsChannel F})
    {rho O : Matrix (Qubits n) (Qubits n) ℂ} (hrho : rho.IsHermitian) (hO : O.IsHermitian) :
    (O * N.val rho).trace.re = ∑ i, ∑ j, coeff Q O i * tm Q N i j * coeff Q rho j := by
  conv_lhs => rw [L38_expand Q hO, L38_expand Q hrho]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [tm, Complex.re_ofReal_mul]
  ring

end QAlgorithms.Papers.Independent.Extend50.P46

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P46 in
theorem solution {n : ℕ} (Q : HermitianBasis n) (N : {F : (Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℂ] (Matrix (Qubits n) (Qubits n) ℂ) // IsChannel F})
    (rho O : (Matrix (Qubits n) (Qubits n) ℂ)) (hrho : IsDensityMatrix rho) (hO : O.IsHermitian)
    (eps Brho BO : ℝ) (heps : 0 < eps) (hBrho : 0 < Brho) (hBO : 0 < BO)
    (hrhoNorm : ∑ i, |coeff Q rho i| = Brho)
    (hONorm : ∑ i, |coeff Q O i| = BO)
    (r : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ)
    (haccuracy : tableGood r (tm Q N) eps) :
    |predict Q r rho O - (O * N.val rho).trace.re| ≤ eps * Brho * BO := by
  classical
  rw [L38_true Q N hrho.1.isHermitian hO, predict, ← Finset.sum_sub_distrib]
  calc |∑ i, (∑ j, coeff Q O i * r i j * coeff Q rho j -
          ∑ j, coeff Q O i * tm Q N i j * coeff Q rho j)|
      ≤ ∑ i, ∑ j, |coeff Q O i| * eps * |coeff Q rho j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [show coeff Q O i * r i j * coeff Q rho j - coeff Q O i * tm Q N i j * coeff Q rho j =
          coeff Q O i * (r i j - tm Q N i j) * coeff Q rho j by ring, abs_mul, abs_mul]
        have h2 := haccuracy i j
        gcongr
    _ = eps * ((∑ i, |coeff Q O i|) * (∑ j, |coeff Q rho j|)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = eps * Brho * BO := by rw [hONorm, hrhoNorm]; ring
