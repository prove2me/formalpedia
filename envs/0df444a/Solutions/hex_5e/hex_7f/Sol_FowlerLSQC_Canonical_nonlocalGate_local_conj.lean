-- Prove2me | solution 1 for FowlerLSQC.Canonical.nonlocalGate_local_conj
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T16:53:03.681496+00:00
-- url     : https://prove2.me/submissions/18015743-b810-4912-95c0-038da286e39e

import Mathlib
import Definitions.hex_f4.hex_b6.Def_FowlerLSQC_Canonical_nonlocalGate
import Definitions.hex_44.hex_b3.Def_FowlerLSQC_Canonical_singleQubitExp

open scoped Kronecker Matrix
open FowlerLSQC.Canonical

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma matrix_pow_entry_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ i j : ι, ‖(A ^ n) i j‖ ≤ M ^ n := by
  let M : ℝ := 1 + ∑ p : ι × ι, ‖A p.1 p.2‖
  have hM0 : 0 ≤ M := by
    have hs : 0 ≤ ∑ p : ι × ι, ‖A p.1 p.2‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨M, hM0, fun n => ?_⟩
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    calc ‖∑ k : ι, (A ^ n) i k * A k j‖
        ≤ ∑ k : ι, ‖(A ^ n) i k * A k j‖ := norm_sum_le _ _
      _ = ∑ k : ι, ‖(A ^ n) i k‖ * ‖A k j‖ := by simp [norm_mul]
      _ ≤ ∑ k : ι, M ^ n * ‖A k j‖ := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (ih i k) (norm_nonneg _)
      _ = M ^ n * ∑ k : ι, ‖A k j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ n * M := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hM0 n)
            have hle : ∑ k : ι, ‖A k j‖ ≤ ∑ p : ι × ι, ‖A p.1 p.2‖ := by
              rw [Fintype.sum_prod_type_right]
              exact Finset.single_le_sum (f := fun b : ι => ∑ a : ι, ‖A a b‖)
                (fun b _ => Finset.sum_nonneg fun a _ => norm_nonneg _)
                (Finset.mem_univ j)
            linarith
      _ = M ^ (n + 1) := by rw [pow_succ]

private lemma exp_units_conj_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V A : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    U * NormedSpace.exp A * V = NormedSpace.exp (U * A * V) := by
  have hexp_eq : ∀ X : Matrix ι ι ℂ,
      NormedSpace.exp X = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • X ^ n) := fun X =>
    congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix ι ι ℂ)) X
  obtain ⟨M, _, hM⟩ := matrix_pow_entry_norm_le A
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • A ^ n)) := by
    have hEntry : ∀ i j : ι, Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • A ^ n) i j) := by
      intro i j
      apply Summable.of_norm_bounded (g := fun n : ℕ => M ^ n / (n.factorial : ℝ))
        (Real.summable_pow_div_factorial M)
      intro n
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hM n i j) (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Pi.summable.mpr (fun i => Pi.summable.mpr (fun j => hEntry i j))
  let f : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun X => U * X * V
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp }
  have hcont : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have hpow : ∀ n : ℕ, U * A ^ n * V = (U * A * V) ^ n := by
    intro n
    induction n with
    | zero => simp [hUV]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc U * (A ^ n * A) * V = U * A ^ n * (V * U) * A * V := by
            rw [hVU]; simp [Matrix.mul_assoc]
        _ = (U * A ^ n * V) * (U * A * V) := by simp [Matrix.mul_assoc]
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (U * A * V) ^ n))
      (U * NormedSpace.exp A * V) := by
    have hm := hsumm.hasSum.map f.toAddMonoidHom hcont
    rw [← hexp_eq A] at hm
    have hfun : (f.toAddMonoidHom ∘ fun n : ℕ => ((n.factorial : ℂ)⁻¹ • A ^ n)) =
        fun n : ℕ => ((n.factorial : ℂ)⁻¹ • (U * A * V) ^ n) := by
      ext n i j
      simp only [Function.comp_apply, LinearMap.toAddMonoidHom_coe, f, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul, hpow n]
    rw [hfun] at hm
    exact hm
  rw [hexp_eq (U * A * V)]
  exact hsum.tsum_eq.symm

private lemma sqrt_two_div_two_eq_inv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [Real.sq_sqrt (by norm_num)]

private lemma exp_I_pi_div_four :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I) := by
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four, sqrt_two_div_two_eq_inv]; push_cast; rfl
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]; push_cast; rfl
  rw [hcos, hsin]; ring

private lemma exp_neg_I_pi_div_four :
    Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) := by
  rw [show -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((-(Real.pi / 4) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four, sqrt_two_div_two_eq_inv]
    push_cast; rfl
  have hsin : Complex.sin ((-(Real.pi / 4) : ℝ) : ℂ) = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_sin, Real.sin_neg, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
    push_cast; rfl
  rw [hcos, hsin]; ring

private lemma singleQubitExp_pauliZ (t : ℝ) :
    singleQubitExp QAlgorithms.pauliZ t =
      Matrix.diagonal (fun a : Bool =>
        if a then Complex.exp (-((t : ℂ) * Complex.I)) else Complex.exp ((t : ℂ) * Complex.I)) := by
  unfold singleQubitExp
  have hdiag : (((t : ℂ) * Complex.I) • QAlgorithms.pauliZ) =
      Matrix.diagonal (fun a : Bool => if a then -((t : ℂ) * Complex.I) else (t : ℂ) * Complex.I) := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.pauliZ]
  rw [hdiag, Matrix.exp_diagonal]
  ext a b
  cases a <;> cases b <;> simp [Complex.exp_eq_exp_ℂ]

private lemma hadamard_pauliZ_hadamard :
    QAlgorithms.hadamard * QAlgorithms.pauliZ * QAlgorithms.hadamard = QAlgorithms.pauliX := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext a b
  cases a <;> cases b <;>
    simp [QAlgorithms.hadamard, QAlgorithms.pauliZ, QAlgorithms.pauliX, Matrix.mul_apply,
      Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2] <;>
    ring

private lemma singleQubitExp_pauliX (t : ℝ) :
    singleQubitExp QAlgorithms.pauliX t =
      QAlgorithms.hadamard * singleQubitExp QAlgorithms.pauliZ t * QAlgorithms.hadamard := by
  unfold singleQubitExp
  rw [exp_units_conj_matrix QAlgorithms.hadamard QAlgorithms.hadamard _
    QAlgorithms.hadamard_mul_self QAlgorithms.hadamard_mul_self]
  rw [Matrix.mul_smul, Matrix.smul_mul, hadamard_pauliZ_hadamard]

private noncomputable def uY : Matrix Bool Bool ℂ := QAlgorithms.phaseS * QAlgorithms.hadamard

private lemma uY_mul_H : uY * uYᴴ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext a b
  cases a <;> cases b <;>
    simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma uY_H_mul : uYᴴ * uY = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext a b
  cases a <;> cases b <;>
    simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma uY_pauliZ_uYH : uY * QAlgorithms.pauliZ * uYᴴ = QAlgorithms.pauliY := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext a b
  cases a <;> cases b <;>
    simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, QAlgorithms.pauliZ, QAlgorithms.pauliY,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma singleQubitExp_pauliY (t : ℝ) :
    singleQubitExp QAlgorithms.pauliY t =
      uY * singleQubitExp QAlgorithms.pauliZ t * uYᴴ := by
  unfold singleQubitExp
  rw [exp_units_conj_matrix uY uYᴴ _ uY_mul_H uY_H_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, uY_pauliZ_uYH]

private lemma expZ_pos_eq :
    singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) =
      Matrix.of fun a b =>
        if a = b then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a then 1 - Complex.I else 1 + Complex.I)
        else 0 := by
  have hp := exp_I_pi_div_four
  have hm := exp_neg_I_pi_div_four
  rw [singleQubitExp_pauliZ]
  ext a b
  cases a <;> cases b
  · simpa using hp
  · simp
  · simp
  · simpa using hm

private lemma expZ_neg_eq :
    singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)) =
      Matrix.of fun a b =>
        if a = b then
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a then 1 + Complex.I else 1 - Complex.I)
        else 0 := by
  have hp := exp_I_pi_div_four
  have hm := exp_neg_I_pi_div_four
  rw [singleQubitExp_pauliZ]
  ext a b
  have h1 : (((-(Real.pi / 4)) : ℝ) : ℂ) * Complex.I = -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have h2 : -((((-(Real.pi / 4)) : ℝ) : ℂ) * Complex.I) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  cases a <;> cases b
  · rw [Matrix.diagonal_apply_eq]; simp only [Bool.false_eq_true, ↓reduceIte, Matrix.of_apply,
      h1, hm]
  · simp
  · simp
  · rw [Matrix.diagonal_apply_eq]; simp only [↓reduceIte, Matrix.of_apply, h2, hp]

private lemma expX_pos_eq :
    singleQubitExp QAlgorithms.pauliX (Real.pi / 4) =
      Matrix.of fun a b =>
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a = b then 1 else Complex.I) := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [singleQubitExp_pauliX, expZ_pos_eq]
  ext a b
  cases a <;> cases b <;>
    simp [QAlgorithms.hadamard, Matrix.mul_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2] <;>
    ring

private lemma expX_neg_eq :
    singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)) =
      Matrix.of fun a b =>
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a = b then 1 else -Complex.I) := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [singleQubitExp_pauliX, expZ_neg_eq]
  ext a b
  cases a <;> cases b <;>
    simp [QAlgorithms.hadamard, Matrix.mul_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2] <;>
    ring

private lemma expY_pos_eq :
    singleQubitExp QAlgorithms.pauliY (Real.pi / 4) =
      Matrix.of fun a b =>
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a = b then 1 else if a then -1 else 1) := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [singleQubitExp_pauliY, expZ_pos_eq]
  ext a b
  cases a <;> cases b <;>
    simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma expY_neg_eq :
    singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)) =
      Matrix.of fun a b =>
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a = b then 1 else if a then 1 else -1) := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [singleQubitExp_pauliY, expZ_neg_eq]
  ext a b
  cases a <;> cases b <;>
    simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma kron_conjTranspose (A B : Matrix Bool Bool ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma kron_mul_kron_conj (A B C D : Matrix Bool Bool ℂ) :
    (A ⊗ₖ B) * (C ⊗ₖ D) * (A ⊗ₖ B)ᴴ = (A * C * Aᴴ) ⊗ₖ (B * D * Bᴴ) := by
  rw [kron_conjTranspose, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

private lemma kron_unitary (A B : Matrix Bool Bool ℂ)
    (hA1 : A * Aᴴ = 1) (hA2 : Aᴴ * A = 1) (hB1 : B * Bᴴ = 1) (hB2 : Bᴴ * B = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1 ∧ (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  constructor
  · rw [kron_conjTranspose, ← Matrix.mul_kronecker_mul, hA1, hB1, Matrix.one_kronecker_one]
  · rw [kron_conjTranspose, ← Matrix.mul_kronecker_mul, hA2, hB2, Matrix.one_kronecker_one]

private lemma nonlocalGate_conj_of_pauli (A B : Matrix Bool Bool ℂ)
    (hA1 : A * Aᴴ = 1) (hA2 : Aᴴ * A = 1) (hB1 : B * Bᴴ = 1) (hB2 : Bᴴ * B = 1)
    (θ θ' : Fin 3 → ℝ)
    (hgen :
      ((θ 0 : ℂ) • ((A * QAlgorithms.pauliX * Aᴴ) ⊗ₖ (B * QAlgorithms.pauliX * Bᴴ)) +
       (θ 1 : ℂ) • ((A * QAlgorithms.pauliY * Aᴴ) ⊗ₖ (B * QAlgorithms.pauliY * Bᴴ)) +
       (θ 2 : ℂ) • ((A * QAlgorithms.pauliZ * Aᴴ) ⊗ₖ (B * QAlgorithms.pauliZ * Bᴴ))) =
      ((θ' 0 : ℂ) • (QAlgorithms.pauliX ⊗ₖ QAlgorithms.pauliX) +
       (θ' 1 : ℂ) • (QAlgorithms.pauliY ⊗ₖ QAlgorithms.pauliY) +
       (θ' 2 : ℂ) • (QAlgorithms.pauliZ ⊗ₖ QAlgorithms.pauliZ))) :
    nonlocalGate θ' = (A ⊗ₖ B) * nonlocalGate θ * (A ⊗ₖ B)ᴴ := by
  obtain ⟨h1, h2⟩ := kron_unitary A B hA1 hA2 hB1 hB2
  unfold nonlocalGate
  rw [exp_units_conj_matrix (A ⊗ₖ B) (A ⊗ₖ B)ᴴ _ h1 h2]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, kron_mul_kron_conj]
  exact hgen.symm

-- Unitarity of the 6 single-qubit gates
private lemma expZ_pos_unitary :
    singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) *
      (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4))ᴴ = 1 ∧
    (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4))ᴴ *
      singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expZ_pos_eq]
  constructor <;> (ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expZ_neg_unitary :
    singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)) *
      (singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)))ᴴ = 1 ∧
    (singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)))ᴴ *
      singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)) = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expZ_neg_eq]
  constructor <;> (ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expY_pos_unitary :
    singleQubitExp QAlgorithms.pauliY (Real.pi / 4) *
      (singleQubitExp QAlgorithms.pauliY (Real.pi / 4))ᴴ = 1 ∧
    (singleQubitExp QAlgorithms.pauliY (Real.pi / 4))ᴴ *
      singleQubitExp QAlgorithms.pauliY (Real.pi / 4) = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expY_pos_eq]
  constructor <;> (ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expY_neg_unitary :
    singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)) *
      (singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)))ᴴ = 1 ∧
    (singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)))ᴴ *
      singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)) = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expY_neg_eq]
  constructor <;> (ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expX_pos_unitary :
    singleQubitExp QAlgorithms.pauliX (Real.pi / 4) *
      (singleQubitExp QAlgorithms.pauliX (Real.pi / 4))ᴴ = 1 ∧
    (singleQubitExp QAlgorithms.pauliX (Real.pi / 4))ᴴ *
      singleQubitExp QAlgorithms.pauliX (Real.pi / 4) = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expX_pos_eq]
  constructor <;> (ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expX_neg_unitary :
    singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)) *
      (singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)))ᴴ = 1 ∧
    (singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)))ᴴ *
      singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)) = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expX_neg_eq]
  constructor <;> (ext a b; cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

-- Conjugation tables for the 6 single-qubit gates
private lemma expZ_pos_conj :
    singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) * QAlgorithms.pauliX *
      (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4))ᴴ = -QAlgorithms.pauliY ∧
    singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) * QAlgorithms.pauliY *
      (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4))ᴴ = QAlgorithms.pauliX ∧
    singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) * QAlgorithms.pauliZ *
      (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4))ᴴ = QAlgorithms.pauliZ := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expZ_pos_eq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expZ_neg_conj :
    singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)) * QAlgorithms.pauliX *
      (singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)))ᴴ = QAlgorithms.pauliY ∧
    singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)) * QAlgorithms.pauliY *
      (singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)))ᴴ = -QAlgorithms.pauliX ∧
    singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)) * QAlgorithms.pauliZ *
      (singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)))ᴴ = QAlgorithms.pauliZ := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expZ_neg_eq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expY_pos_conj :
    singleQubitExp QAlgorithms.pauliY (Real.pi / 4) * QAlgorithms.pauliX *
      (singleQubitExp QAlgorithms.pauliY (Real.pi / 4))ᴴ = QAlgorithms.pauliZ ∧
    singleQubitExp QAlgorithms.pauliY (Real.pi / 4) * QAlgorithms.pauliY *
      (singleQubitExp QAlgorithms.pauliY (Real.pi / 4))ᴴ = QAlgorithms.pauliY ∧
    singleQubitExp QAlgorithms.pauliY (Real.pi / 4) * QAlgorithms.pauliZ *
      (singleQubitExp QAlgorithms.pauliY (Real.pi / 4))ᴴ = -QAlgorithms.pauliX := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expY_pos_eq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expY_neg_conj :
    singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)) * QAlgorithms.pauliX *
      (singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)))ᴴ = -QAlgorithms.pauliZ ∧
    singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)) * QAlgorithms.pauliY *
      (singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)))ᴴ = QAlgorithms.pauliY ∧
    singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)) * QAlgorithms.pauliZ *
      (singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)))ᴴ = QAlgorithms.pauliX := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expY_neg_eq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expX_pos_conj :
    singleQubitExp QAlgorithms.pauliX (Real.pi / 4) * QAlgorithms.pauliX *
      (singleQubitExp QAlgorithms.pauliX (Real.pi / 4))ᴴ = QAlgorithms.pauliX ∧
    singleQubitExp QAlgorithms.pauliX (Real.pi / 4) * QAlgorithms.pauliY *
      (singleQubitExp QAlgorithms.pauliX (Real.pi / 4))ᴴ = -QAlgorithms.pauliZ ∧
    singleQubitExp QAlgorithms.pauliX (Real.pi / 4) * QAlgorithms.pauliZ *
      (singleQubitExp QAlgorithms.pauliX (Real.pi / 4))ᴴ = QAlgorithms.pauliY := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expX_pos_eq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

private lemma expX_neg_conj :
    singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)) * QAlgorithms.pauliX *
      (singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)))ᴴ = QAlgorithms.pauliX ∧
    singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)) * QAlgorithms.pauliY *
      (singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)))ᴴ = QAlgorithms.pauliZ ∧
    singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)) * QAlgorithms.pauliZ *
      (singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)))ᴴ = -QAlgorithms.pauliY := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  rw [expX_neg_eq]
  refine ⟨?_, ?_, ?_⟩ <;> (ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq] <;> ring)

theorem solution (θ : Fin 3 → ℝ) :
    nonlocalGate ![θ 1, θ 0, θ 2] =
        (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliZ (Real.pi / 4)) * nonlocalGate θ *
          (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliZ (Real.pi / 4))ᴴ ∧
    nonlocalGate ![θ 2, θ 1, θ 0] =
        (singleQubitExp QAlgorithms.pauliY (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliY (Real.pi / 4)) * nonlocalGate θ *
          (singleQubitExp QAlgorithms.pauliY (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliY (Real.pi / 4))ᴴ ∧
    nonlocalGate ![θ 0, θ 2, θ 1] =
        (singleQubitExp QAlgorithms.pauliX (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliX (Real.pi / 4)) * nonlocalGate θ *
          (singleQubitExp QAlgorithms.pauliX (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliX (Real.pi / 4))ᴴ ∧
    nonlocalGate ![-θ 1, -θ 0, θ 2] =
        (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4))) * nonlocalGate θ *
          (singleQubitExp QAlgorithms.pauliZ (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliZ (-(Real.pi / 4)))ᴴ ∧
    nonlocalGate ![-θ 2, θ 1, -θ 0] =
        (singleQubitExp QAlgorithms.pauliY (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4))) * nonlocalGate θ *
          (singleQubitExp QAlgorithms.pauliY (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliY (-(Real.pi / 4)))ᴴ ∧
    nonlocalGate ![θ 0, -θ 2, -θ 1] =
        (singleQubitExp QAlgorithms.pauliX (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4))) * nonlocalGate θ *
          (singleQubitExp QAlgorithms.pauliX (Real.pi / 4) ⊗ₖ
            singleQubitExp QAlgorithms.pauliX (-(Real.pi / 4)))ᴴ := by
  obtain ⟨hZp1, hZp2⟩ := expZ_pos_unitary
  obtain ⟨hZm1, hZm2⟩ := expZ_neg_unitary
  obtain ⟨hYp1, hYp2⟩ := expY_pos_unitary
  obtain ⟨hYm1, hYm2⟩ := expY_neg_unitary
  obtain ⟨hXp1, hXp2⟩ := expX_pos_unitary
  obtain ⟨hXm1, hXm2⟩ := expX_neg_unitary
  obtain ⟨hZpX, hZpY, hZpZ⟩ := expZ_pos_conj
  obtain ⟨hZmX, hZmY, hZmZ⟩ := expZ_neg_conj
  obtain ⟨hYpX, hYpY, hYpZ⟩ := expY_pos_conj
  obtain ⟨hYmX, hYmY, hYmZ⟩ := expY_neg_conj
  obtain ⟨hXpX, hXpY, hXpZ⟩ := expX_pos_conj
  obtain ⟨hXmX, hXmY, hXmZ⟩ := expX_neg_conj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply nonlocalGate_conj_of_pauli _ _ hZp1 hZp2 hZp1 hZp2
    rw [hZpX, hZpY, hZpZ]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  · apply nonlocalGate_conj_of_pauli _ _ hYp1 hYp2 hYp1 hYp2
    rw [hYpX, hYpY, hYpZ]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  · apply nonlocalGate_conj_of_pauli _ _ hXp1 hXp2 hXp1 hXp2
    rw [hXpX, hXpY, hXpZ]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  · apply nonlocalGate_conj_of_pauli _ _ hZp1 hZp2 hZm1 hZm2
    rw [hZpX, hZpY, hZpZ, hZmX, hZmY, hZmZ]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  · apply nonlocalGate_conj_of_pauli _ _ hYp1 hYp2 hYm1 hYm2
    rw [hYpX, hYpY, hYpZ, hYmX, hYmY, hYmZ]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
  · apply nonlocalGate_conj_of_pauli _ _ hXp1 hXp2 hXm1 hXm2
    rw [hXpX, hXpY, hXpZ, hXmX, hXmY, hXmZ]
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
