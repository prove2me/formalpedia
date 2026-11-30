-- Prove2me | solution 1 for CliffordCert.Optimal.matrix_norm_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:14.96315+00:00
-- url     : https://prove2.me/submissions/914d2681-3cad-4222-a2e6-40ada419cb86

import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open CliffordCert.Optimal
namespace T1MNF
variable {I : Type} [Fintype I] [DecidableEq I]
lemma spec (X : Mat I) (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Mat I) * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      star (hX.eigenvectorUnitary : Mat I) := by
  conv_lhs => rw [hX.spectral_theorem]
  rfl
lemma conj_mul (U : Mat I) (hU : star U * U = 1) (d e : I → ℂ) :
    (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal (fun i => d i * e i) * star U := by
  have : U * Matrix.diagonal d * star U * (U * Matrix.diagonal e * star U) =
      U * Matrix.diagonal d * (star U * U) * Matrix.diagonal e * star U := by
    simp only [Matrix.mul_assoc]
  rw [this, hU, Matrix.mul_one, Matrix.mul_assoc U (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
lemma trace_conj (U : Mat I) (hU : star U * U = 1) (d : I → ℂ) :
    Matrix.trace (U * Matrix.diagonal d * star U) = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
lemma conj_psd (U : Mat I) (d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star U).PosSemidef := by
  have := (Matrix.PosSemidef.diagonal (R := ℂ) (n := I)
      (d := fun i => ((d i : ℝ) : ℂ)) (fun i => by
        simp only [Pi.zero_apply]; exact_mod_cast hd i)).mul_mul_conjTranspose_same U
  simpa [Matrix.star_eq_conjTranspose] using this
lemma re_trace_mul_spec (X : Mat I) (hX : X.IsHermitian) (M : Mat I) :
    (Matrix.trace (M * X)).re = ∑ i, hX.eigenvalues i *
      (star ⇑(hX.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hX.eigenvectorBasis i))).re := by
  set U : Mat I := (hX.eigenvectorUnitary : Mat I) with hUdef
  have hs := spec X hX
  have e : M * X = M * U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    calc M * X = M * (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star U) :=
          congrArg (M * ·) hs
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_cycle, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [Matrix.diag, Matrix.mul_diagonal]
  rw [Complex.re_mul_ofReal, mul_comm]
  congr 2
lemma unit_eig (X : Mat I) (hX : X.IsHermitian) (i : I) :
    (star ⇑(hX.eigenvectorBasis i) ⬝ᵥ ⇑(hX.eigenvectorBasis i)).re = 1 := by
  have h1 := hX.eigenvectorBasis.orthonormal.1 i
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, h1]
  simp
lemma quad_bounds (S : Mat I) (h1 : (1 + S).PosSemidef) (h2 : (1 - S).PosSemidef) (v : I → ℂ)
    (hv : (star v ⬝ᵥ v).re = 1) :
    |(star v ⬝ᵥ (S *ᵥ v)).re| ≤ 1 := by
  have a := h1.re_dotProduct_nonneg v
  have b := h2.re_dotProduct_nonneg v
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_sub, map_add, map_sub] at a b
  simp only [RCLike.re_to_complex] at a b
  rw [abs_le]; constructor <;> linarith
lemma born_le (X : Mat I) (hX : X.IsHermitian) (S : Mat I)
    (h1 : (1 + S).PosSemidef) (h2 : (1 - S).PosSemidef) :
    born S X ≤ WildeQIT.traceNorm X := by
  rw [(Tools.hermitian_norm_facts X hX).1, born, re_trace_mul_spec X hX S]
  apply Finset.sum_le_sum; intro i _
  have q := quad_bounds S h1 h2 _ (unit_eig X hX i)
  calc hX.eigenvalues i * _ ≤ |hX.eigenvalues i * _| := le_abs_self _
    _ = |hX.eigenvalues i| * |_| := abs_mul _ _
    _ ≤ |hX.eigenvalues i| * 1 := mul_le_mul_of_nonneg_left q (abs_nonneg _)
    _ = _ := mul_one _
lemma born_nonneg (A B : Mat I) (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ born A B := by
  rw [born, re_trace_mul_spec B hB.1 A]
  apply Finset.sum_nonneg; intro i _
  exact mul_nonneg (hB.eigenvalues_nonneg i) (by simpa using hA.re_dotProduct_nonneg _)
lemma variational (X : Mat I) (hX : X.IsHermitian) :
    ∃ S : Mat I, S.IsHermitian ∧ (1+S).PosSemidef ∧ (1-S).PosSemidef ∧
        born S X = WildeQIT.traceNorm X := by
  set U : Mat I := (hX.eigenvectorUnitary : Mat I)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set s : I → ℝ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  refine ⟨U * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * star U, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Pi.star_def, Complex.conj_ofReal]
  · have : 1 + U * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * star U =
        U * Matrix.diagonal (fun i => (((1 + s i : ℝ)) : ℂ)) * star U := by
      have h1 : (1 : Mat I) = U * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * star U := by
        simp [hU']
      conv_lhs => rw [h1]
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      simp
    rw [this]; apply conj_psd; intro i; simp only [s]; split_ifs <;> norm_num
  · have : 1 - U * Matrix.diagonal (fun i => ((s i : ℝ) : ℂ)) * star U =
        U * Matrix.diagonal (fun i => (((1 - s i : ℝ)) : ℂ)) * star U := by
      have h1 : (1 : Mat I) = U * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * star U := by
        simp [hU']
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      simp
    rw [this]; apply conj_psd; intro i; simp only [s]; split_ifs <;> norm_num
  · rw [(Tools.hermitian_norm_facts X hX).1, born]
    conv_lhs => rw [spec X hX]
    rw [conj_mul U hU, trace_conj U hU, Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
lemma sqrt_comm (T Y : Mat I) (hT : T.PosSemidef) (hY : Y.IsHermitian) :
    (Matrix.trace (CFC.sqrt T * Y * CFC.sqrt T * Y)).re ≤ (Matrix.trace (T * Y^2)).re := by
  have hT0 : 0 ≤ T := Matrix.nonneg_iff_posSemidef.mpr hT
  set R := CFC.sqrt T with hRdef
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg T
  have hRh : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp hR0).1
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT0
  have hYh : Yᴴ = Y := hY
  set C := R * Y - Y * R with hCdef
  have hC := (Matrix.posSemidef_conjTranspose_mul_self C).trace_nonneg
  have hCh : Cᴴ = Y * R - R * Y := by
    simp [hCdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hRh, hYh]
  have t1 : Matrix.trace (Y * R * (R * Y)) = Matrix.trace (T * Y ^ 2) := by
    rw [← hRR, pow_two, show Y * R * (R * Y) = Y * (R * R * Y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm Y, Matrix.mul_assoc (R * R)]
  have t2 : Matrix.trace (R * Y * (Y * R)) = Matrix.trace (T * Y ^ 2) := by
    rw [Matrix.trace_mul_comm (R * Y), t1]
  have t3 : Matrix.trace (Y * R * (Y * R)) = Matrix.trace (R * Y * R * Y) := by
    rw [show Y * R * (Y * R) = Y * (R * Y * R) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm Y]
  have t4 : Matrix.trace (R * Y * (R * Y)) = Matrix.trace (R * Y * R * Y) := by
    simp only [Matrix.mul_assoc]
  have hCt : Matrix.trace (Cᴴ * C) =
      2 * Matrix.trace (T * Y ^ 2) - 2 * Matrix.trace (R * Y * R * Y) := by
    rw [hCh, hCdef]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, t1, t2, t3, t4]
    ring
  rw [hCt] at hC
  have := (Complex.nonneg_iff.mp hC).1
  simp only [Complex.sub_re, Complex.mul_re] at this
  norm_num at this
  linarith
section L2
open scoped Matrix.Norms.L2Operator
lemma opNorm_bdd (X : Mat I) : BddAbove {t | ∃ v : EuclideanSpace ℂ I, ‖v‖ ≤ 1 ∧
    t = ‖WithLp.toLp 2 (Matrix.mulVec X (WithLp.ofLp v))‖} := by
  refine ⟨‖X‖, ?_⟩
  rintro t ⟨v, hv, rfl⟩
  have h := Matrix.l2_opNorm_mulVec X v
  calc _ = ‖(EuclideanSpace.equiv I ℂ).symm (X *ᵥ v)‖ := rfl
    _ ≤ ‖X‖ * ‖v‖ := h
    _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = ‖X‖ := mul_one _
end L2
lemma abs_eig_le_opNorm (X : Mat I) (hX : X.IsHermitian) (i : I) :
    |hX.eigenvalues i| ≤ opNorm X := by
  unfold opNorm
  apply le_csSup (opNorm_bdd X)
  refine ⟨hX.eigenvectorBasis i, (hX.eigenvectorBasis.orthonormal.1 i).le, ?_⟩
  have h := hX.mulVec_eigenvectorBasis i
  have : WithLp.toLp 2 (X *ᵥ WithLp.ofLp (hX.eigenvectorBasis i)) =
      (hX.eigenvalues i : ℂ) • hX.eigenvectorBasis i := by
    rw [show WithLp.ofLp (hX.eigenvectorBasis i) = ⇑(hX.eigenvectorBasis i) from rfl, h]
    rfl
  rw [this, norm_smul, hX.eigenvectorBasis.orthonormal.1 i, mul_one]
  simp
lemma contraction {J : Type} [Fintype J] [DecidableEq J] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hpos : ∀ A, A.PosSemidef → (Φ A).PosSemidef)
    (htp : ∀ A, Matrix.trace (Φ A) = Matrix.trace A) (X : Mat I) (hX : X.IsHermitian) :
    WildeQIT.traceNorm (Φ X) ≤ WildeQIT.traceNorm X := by
  set U : Mat I := (hX.eigenvectorUnitary : Mat I)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  set P := U * Matrix.diagonal (fun i => ((max (hX.eigenvalues i) 0 : ℝ) : ℂ)) * star U
  set N := U * Matrix.diagonal (fun i => ((max (-hX.eigenvalues i) 0 : ℝ) : ℂ)) * star U
  have hP : P.PosSemidef := conj_psd U _ (fun i => le_max_right _ _)
  have hN : N.PosSemidef := conj_psd U _ (fun i => le_max_right _ _)
  have hXPN : X = P - N := by
    conv_lhs => rw [spec X hX]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3; funext i
    rw [← Complex.ofReal_sub, max_zero_sub_eq_self]
  have hΦX : Φ X = Φ P - Φ N := by rw [hXPN, map_sub]
  have hHerm : (Φ X).IsHermitian := by
    rw [hΦX]; exact (hpos P hP).1.sub (hpos N hN).1
  obtain ⟨S, -, h1, h2, hS⟩ := variational (Φ X) hHerm
  rw [← hS, born, hΦX, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have a := born_nonneg _ _ h2 (hpos P hP)
  have b := born_nonneg _ _ h1 (hpos N hN)
  simp only [born, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_add, Complex.sub_re, Complex.add_re] at a b
  simp only [htp] at a b
  have hPt : (Matrix.trace P).re + (Matrix.trace N).re = WildeQIT.traceNorm X := by
    rw [(Tools.hermitian_norm_facts X hX).1, trace_conj U hU, trace_conj U hU, Complex.re_sum,
      Complex.re_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    simp only [Complex.ofReal_re]
    rcases le_total 0 (hX.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  linarith
end T1MNF
attribute [local instance] Classical.propDecidable Classical.decEq
open T1MNF in
theorem solution (d : ℕ) (_hd : 1 ≤ d) :
    (∀ X : Mat (Fin d), X.IsHermitian →
      WildeQIT.traceNorm X ≤ Real.sqrt (d : ℝ) * hsNorm X ∧
      hsSq X ≤ opNorm X * WildeQIT.traceNorm X) ∧
    (∀ X : Mat (Fin d), X.IsHermitian →
      (∃ S : Mat (Fin d), S.IsHermitian ∧ (1+S).PosSemidef ∧ (1-S).PosSemidef ∧
        born S X = WildeQIT.traceNorm X) ∧
      (∀ S : Mat (Fin d), S.IsHermitian → (1+S).PosSemidef → (1-S).PosSemidef →
        born S X ≤ WildeQIT.traceNorm X)) ∧
    (∀ A B : Mat (Fin d), A.PosSemidef → B.PosSemidef → 0 ≤ born A B) ∧
    (∀ T Y : Mat (Fin d), T.PosSemidef → Y.IsHermitian →
      (Matrix.trace (CFC.sqrt T * Y * CFC.sqrt T * Y)).re ≤
        (Matrix.trace (T * Y^2)).re) ∧
    (∀ (r : ℕ) (Φ : Mat (Fin d) →ₗ[ℂ] Mat (Fin r)),
      (∀ A, A.PosSemidef → (Φ A).PosSemidef) →
      (∀ A, Matrix.trace (Φ A) = Matrix.trace A) →
      ∀ X : Mat (Fin d), X.IsHermitian →
        WildeQIT.traceNorm (Φ X) ≤ WildeQIT.traceNorm X) := by
  refine ⟨fun X hX => ⟨?_, ?_⟩, fun X hX => ⟨variational X hX, fun S _ h1 h2 => born_le X hX S h1 h2⟩,
    fun A B hA hB => born_nonneg A B hA hB, fun T Y hT hY => sqrt_comm T Y hT hY,
    fun r Φ hpos htp X hX => contraction Φ hpos htp X hX⟩
  · have := (Tools.hermitian_norm_facts X hX).2.2.1
    simpa [Fintype.card_fin] using this
  · obtain ⟨h1, h2, -⟩ := Tools.hermitian_norm_facts X hX
    rw [h1, h2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (abs_eig_le_opNorm X hX i) (abs_nonneg _)
