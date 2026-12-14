-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P63.conditional_min_actual_marginal
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:56.535318+00:00
-- url     : https://prove2.me/submissions/f7e450d1-372e-4bd1-b690-391df919dc12

import Definitions.hex_00.hex_c2.Def_QAlgorithms_Papers_Independent_Intakenext100_P63

noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P67 (conditionalMinEntropy)
open QAlgorithms.Papers.Independent.Intakenext100.P63
open scoped Matrix ComplexOrder MatrixOrder Kronecker

section
variable {A B : Type} [Fintype A] [Fintype B]

private lemma trace_left_eq (rho : Mat (A × B)) :
    (traceLeft rho).trace = rho.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, traceLeft, Matrix.of_apply,
    Fintype.sum_prod_type_right]

private lemma marginal_density {rho : Mat (A × B)} (hrho : IsDensityMatrix rho) :
    IsDensityMatrix (traceLeft rho) := by
  refine ⟨?_, (trace_left_eq rho).trans hrho.2⟩
  have heq : traceLeft rho = ∑ a : A, rho.submatrix (Prod.mk a) (Prod.mk a) := by
    ext b c
    simp only [traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun a _ => hrho.1.submatrix (Prod.mk a)

variable [DecidableEq A]

private lemma trace_tensor_mul (rho : Mat (A × B)) (M : Mat B) :
    (((1 : Mat A) ⊗ₖ M) * rho).trace = (M * traceLeft rho).trace := by
  have heq : traceLeft (((1 : Mat A) ⊗ₖ M) * rho) = M * traceLeft rho := by
    ext b c
    simp [traceLeft, Matrix.mul_apply, Fintype.sum_prod_type_right,
      Matrix.one_apply, ite_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [← trace_left_eq, heq]

-- A marginal kernel operator annihilates the entire state after tensoring with I.
private lemma tensor_annihilates {rho : Mat (A × B)} (hrho : IsDensityMatrix rho)
    (M : Mat B) (hM : M * traceLeft rho = 0) :
    ((1 : Mat A) ⊗ₖ M) * rho = 0 := by
  let X := (1 : Mat A) ⊗ₖ M
  have hz : (X * rho * Xᴴ).trace = 0 := by
    unfold X
    rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_tensor_mul, Matrix.mul_assoc,
      hM, Matrix.mul_zero, Matrix.trace_zero]
  classical
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hrho.1.nonneg
  rw [Matrix.star_eq_conjTranspose] at hY
  have hXY : X * Y = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X Y, ← hY]
    exact hz
  change X * rho = 0
  rw [hY, ← Matrix.mul_assoc, hXY, Matrix.zero_mul]

variable [DecidableEq B]

private lemma tensor_fixes {rho : Mat (A × B)} (hrho : IsDensityMatrix rho)
    (P : Mat B) (hP : P * traceLeft rho = traceLeft rho) :
    ((1 : Mat A) ⊗ₖ P) * rho = rho := by
  have hz := tensor_annihilates hrho (1 - P) (by
    rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self])
  calc
    _ = ((1 : Mat A) ⊗ₖ (1 - P)) * rho + ((1 : Mat A) ⊗ₖ P) * rho := by rw [hz, zero_add]
    _ = rho := by rw [← Matrix.add_mul, ← Matrix.kronecker_add, sub_add_cancel,
        Matrix.one_kronecker_one, Matrix.one_mul]

-- All functions are continuous on the finite spectrum, even at a zero eigenvalue.
private lemma sqrt_identities {σ : Mat B} (hσ : σ.PosSemidef) :
    cfc Real.sqrt σ * cfc Real.sqrt σ = σ ∧
    cfc Real.sqrt σ * supportInvSqrt σ * σ = σ := by
  have hf : (spectrum ℝ σ).Finite := by
    rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hid := cfc_id' ℝ σ (Matrix.isHermitian_iff_isSelfAdjoint.mp hσ.isHermitian)
  constructor
  · rw [← cfc_mul _ _ _ (hf.continuousOn _) (hf.continuousOn _)]
    refine (cfc_congr ?_).trans hid
    intro x hx
    exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hσ.nonneg hx)
  · unfold supportInvSqrt
    rw [← cfc_mul _ _ _ (hf.continuousOn _) (hf.continuousOn _)]
    conv_lhs => rhs; rw [← hid]
    rw [← cfc_mul _ _ _ (hf.continuousOn _) (hf.continuousOn _)]
    refine (cfc_congr ?_).trans hid
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hp := lt_of_le_of_ne (spectrum_nonneg_of_nonneg hσ.nonneg hx) (Ne.symm hx0)
      simp only [mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_mul]

open scoped Matrix.Norms.L2Operator in
private lemma marginal_bound {rho : Mat (A × B)} (hrho : IsDensityMatrix rho) :
    let S := (1 : Mat A) ⊗ₖ supportInvSqrt (traceLeft rho)
    ((specNorm (S * rho * S) : ℂ) • ((1 : Mat A) ⊗ₖ traceLeft rho) - rho).PosSemidef := by
  intro S
  let T := (1 : Mat A) ⊗ₖ cfc Real.sqrt (traceLeft rho)
  obtain ⟨hsq, hproj⟩ := sqrt_identities (marginal_density hrho).1
  have hT : Tᴴ = T := by
    unfold T
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt (traceLeft rho))).eq]
  have hS : Sᴴ = S := by
    unfold S supportInvSqrt
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr
        (cfc_predicate (fun x : ℝ => (Real.sqrt x)⁻¹) (traceLeft rho))).eq]
  have hTT : T * T = (1 : Mat A) ⊗ₖ traceLeft rho := by
    unfold T
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hsq]
  have hL : T * S * rho = rho := by
    unfold T S
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact tensor_fixes hrho _ hproj
  have hR : rho * (S * T) = rho := by
    simpa only [Matrix.conjTranspose_mul, hT, hS, hrho.1.isHermitian.eq] using
      congrArg Matrix.conjTranspose hL
  have hX : IsSelfAdjoint (S * rho * S) := by
    apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    simpa only [hS] using (hrho.1.mul_mul_conjTranspose_same S).isHermitian
  have h := CStarAlgebra.star_right_conjugate_le_norm_smul (a := T) hX
  rw [Matrix.star_eq_conjTranspose, hT, hTT, ← Matrix.mul_assoc T,
    ← Matrix.mul_assoc T, hL, Matrix.mul_assoc, hR] at h
  have hsmul (r : ℝ) (M : Mat (A × B)) : (r : ℂ) • M = r • M := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [hsmul]
  exact Matrix.le_iff.mp h

omit [DecidableEq B]

private lemma trace_bound {rho : Mat (A × B)} (hrho : IsDensityMatrix rho)
    {σ : Mat B} (hσ : IsDensityMatrix σ) {c : ℝ}
    (hc : ((c : ℂ) • ((1 : Mat A) ⊗ₖ σ) - rho).PosSemidef) :
    1 ≤ c * Fintype.card A := by
  have h := hc.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_kronecker, Matrix.trace_one,
    hσ.2, mul_one, hrho.2, smul_eq_mul] at h
  have hreal := (Complex.nonneg_iff.mp h).1
  simpa [Complex.mul_re, sub_nonneg] using hreal

private lemma entropy_ne_top [Nonempty A] {rho : Mat (A × B)} (hrho : IsDensityMatrix rho) :
    conditionalMinEntropy rho ≠ ⊤ := by
  have hub : conditionalMinEntropy rho ≤ (Real.logb 2 (Fintype.card A) : EReal) := by
    apply sSup_le
    rintro _ ⟨t, rfl, σ, hσ, ht⟩
    apply EReal.coe_le_coe_iff.mpr
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < Fintype.card A)).mpr
    have h : 1 ≤ (2 : ℝ) ^ (-t) * Fintype.card A := trace_bound hrho hσ ht
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t), mul_one] at h
    exact h
  exact ne_of_lt (lt_of_le_of_lt hub (EReal.coe_lt_top _))

end

theorem solution {A B : Type}
    [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B]
    (rho : Mat (A × B)) (hrho : IsDensityMatrix rho) :
    marginalMinEntropy rho ≤ conditionalMinBits rho := by
  let S := (1 : Mat A) ⊗ₖ supportInvSqrt (traceLeft rho)
  let c := specNorm (S * rho * S)
  have hc : ((c : ℂ) • ((1 : Mat A) ⊗ₖ traceLeft rho) - rho).PosSemidef :=
    marginal_bound hrho
  have hm := marginal_density hrho
  have hp : 0 < c := by
    have h := trace_bound hrho hm hc
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _)))
      (lt_of_lt_of_le zero_lt_one h)
  have hle : ((-Real.logb 2 c : ℝ) : EReal) ≤ conditionalMinEntropy rho := by
    apply le_sSup
    refine ⟨-Real.logb 2 c, rfl, traceLeft rho, hm, ?_⟩
    change ((((2 : ℝ) ^ (- -Real.logb 2 c) : ℝ) : ℂ) • ((1 : Mat A) ⊗ₖ traceLeft rho) -
      rho).PosSemidef
    rw [neg_neg, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hp]
    exact hc
  have h := EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) (entropy_ne_top hrho)
  rw [EReal.toReal_coe] at h
  exact h

end
