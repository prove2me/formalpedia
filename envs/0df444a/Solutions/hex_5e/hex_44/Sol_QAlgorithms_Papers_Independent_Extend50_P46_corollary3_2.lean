-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P46.corollary3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:24:19.87177+00:00
-- url     : https://prove2.me/submissions/109e9e8c-d453-4fa6-971a-286f644cb95e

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

lemma L38_frob_sq (A : Matrix (Qubits n) (Qubits n) ℂ) :
    frobNorm A ^ 2 = ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
  unfold frobNorm
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

lemma L38_frob_nonneg (A : Matrix (Qubits n) (Qubits n) ℂ) : 0 ≤ frobNorm A := by
  unfold frobNorm
  rw [Matrix.frobenius_norm_def]
  positivity

lemma C32_frob_trace {A : Matrix (Qubits n) (Qubits n) ℂ} (hA : A.IsHermitian) :
    (((∑ a, ∑ b, ‖A a b‖ ^ 2 : ℝ)) : ℂ) = (A * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hb : A b a = star (A a b) := by
    simpa using (congrFun (congrFun hA.eq b) a).symm
  rw [hb, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma C32_parseval (Q : HermitianBasis n) {O : Matrix (Qubits n) (Qubits n) ℂ}
    (hO : O.IsHermitian) : ∑ i, coeff Q O i ^ 2 = frobNorm O ^ 2 := by
  have h : (O * O).trace = ∑ i, ((coeff Q O i ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [L38_expand Q hO]
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, Q.orthogonal, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [L38_frob_sq]
  have h2 := C32_frob_trace hO
  rw [h] at h2
  exact_mod_cast h2.symm

lemma C32_sum_abs_le (f : Fin (4 ^ n) → ℝ) (s : ℕ) (hs : supportCount f ≤ s) (c : ℝ)
    (hc : ∀ i, |f i| ≤ c) : ∑ i, |f i| ≤ s * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  rw [← Finset.sum_filter_ne_zero]
  calc ∑ i ∈ Finset.univ.filter (fun i => |f i| ≠ 0), |f i|
      ≤ ∑ _i ∈ Finset.univ.filter (fun i => |f i| ≠ 0), c := Finset.sum_le_sum fun i _ => hc i
    _ = (supportCount f : ℝ) * c := by
        simp [supportCount]
    _ ≤ s * c := by gcongr

lemma C32_sum_abs_sqrt (f : Fin (4 ^ n) → ℝ) (s : ℕ) (hs : supportCount f ≤ s) :
    ∑ i, |f i| ≤ Real.sqrt s * Real.sqrt (∑ i, f i ^ 2) := by
  set F := Finset.univ.filter (fun i => f i ≠ 0)
  have e : ∑ i, |f i| = ∑ i ∈ F, 1 * |f i| := by
    rw [← Finset.sum_filter_ne_zero]
    simp [F]
  have h := Real.sum_mul_le_sqrt_mul_sqrt F (fun _ => (1 : ℝ)) (fun i => |f i|)
  rw [e]
  refine h.trans ?_
  have hc : ∑ i ∈ F, (1 : ℝ) ^ 2 ≤ s := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hs
  have hq : ∑ i ∈ F, |f i| ^ 2 ≤ ∑ i, f i ^ 2 := by
    simp only [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => sq_nonneg _
  gcongr

open scoped MatrixOrder in
lemma L38_trace_le (A : Matrix (Qubits n) (Qubits n) ℂ) {rho : Matrix (Qubits n) (Qubits n) ℂ}
    (hrho : IsDensityMatrix rho) : ‖(A * rho).trace‖ ≤ specNorm A := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hrho.1.nonneg
  let x : Qubits n → EuclideanSpace ℂ (Qubits n) := fun k => WithLp.toLp 2 (fun a => star (B k a))
  have key : (A * rho).trace =
      ∑ k, inner ℂ (x k) (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (x k))) := by
    rw [hB]
    simp only [x, EuclideanSpace.inner_eq_star_dotProduct, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.star_apply,
      Finset.sum_mul]
    simp only [Pi.star_apply, star_star, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  have hnorm : ∑ k, ‖x k‖ ^ 2 = 1 := by
    have ht := hrho.2
    rw [hB] at ht
    have h : ((∑ k, ‖x k‖ ^ 2 : ℝ) : ℂ) = (star B * B).trace := by
      simp only [x, EuclideanSpace.norm_sq_eq, norm_star, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.star_apply, Complex.ofReal_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [ht] at h
    exact_mod_cast h
  have hop : ∀ k, ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp (x k))‖ ≤ specNorm A * ‖x k‖ :=
    fun k => Matrix.l2_opNorm_mulVec A (x k)
  rw [key]
  calc ‖∑ k, inner ℂ (x k) (WithLp.toLp 2 (A *ᵥ WithLp.ofLp (x k)))‖
      ≤ ∑ k, ‖x k‖ * (specNorm A * ‖x k‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact (norm_inner_le_norm _ _).trans (by gcongr; exact hop k)
    _ = specNorm A * ∑ k, ‖x k‖ ^ 2 := by rw [Finset.mul_sum]; congr 1; ext k; ring
    _ = specNorm A := by rw [hnorm, mul_one]

lemma L38_coeff_spec (Q : HermitianBasis n) {rho : Matrix (Qubits n) (Qubits n) ℂ}
    (hrho : IsDensityMatrix rho) (j : Fin (4 ^ n)) :
    |coeff Q rho j| ≤ basisNorm Q :=
  (Complex.abs_re_le_norm _).trans ((L38_trace_le _ hrho).trans
    (le_csSup (Set.finite_range _).bddAbove ⟨j, rfl⟩))

end QAlgorithms.Papers.Independent.Extend50.P46

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P46 in
theorem solution {n : ℕ} (Q : HermitianBasis n) (N : {F : (Matrix (Qubits n) (Qubits n) ℂ) →ₗ[ℂ] (Matrix (Qubits n) (Qubits n) ℂ) // IsChannel F})
    (rho O : (Matrix (Qubits n) (Qubits n) ℂ)) (hrho : IsDensityMatrix rho) (hO : O.IsHermitian)
    (srho sO : ℕ) (hrhoSparse : supportCount (coeff Q rho) ≤ srho)
    (hOSparse : supportCount (coeff Q O) ≤ sO)
    (eps : ℝ) (heps : 0 < eps)
    (r : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℝ)
    (haccuracy : tableGood r (tm Q N) eps) :
    |predict Q r rho O - (O * N.val rho).trace.re| ≤
      eps * srho * Real.sqrt sO * frobNorm O * basisNorm Q := by
  classical
  have hO1 : ∑ i, |coeff Q O i| ≤ Real.sqrt sO * frobNorm O := by
    have h := C32_sum_abs_sqrt (coeff Q O) sO hOSparse
    rwa [C32_parseval Q hO, Real.sqrt_sq (L38_frob_nonneg O)] at h
  have hr1 : ∑ j, |coeff Q rho j| ≤ srho * basisNorm Q :=
    C32_sum_abs_le _ srho hrhoSparse _ (L38_coeff_spec Q hrho)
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
    _ ≤ eps * ((Real.sqrt sO * frobNorm O) * (srho * basisNorm Q)) := by
        have h0 : 0 ≤ ∑ j, |coeff Q rho j| := Finset.sum_nonneg fun j _ => abs_nonneg _
        have h1 : 0 ≤ Real.sqrt sO * frobNorm O :=
          mul_nonneg (Real.sqrt_nonneg _) (L38_frob_nonneg O)
        gcongr
    _ = eps * srho * Real.sqrt sO * frobNorm O * basisNorm Q := by ring
