-- Prove2me | solution 1 for FowlerLSQC.Canonical.canonical_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T16:55:42.976046+00:00
-- url     : https://prove2.me/submissions/32c9b6b6-c11b-4325-aabf-ff220359807e

import Mathlib
import Definitions.hex_11.hex_19.Def_FowlerLSQC_Canonical_InChamber
import Definitions.hex_ba.hex_5f.Def_FowlerLSQC_Canonical_IsCanonicalDecomposition
import Definitions.hex_3a.hex_9f.Def_FowlerLSQC_Canonical_magicQ
import Definitions.hex_44.hex_b3.Def_FowlerLSQC_Canonical_singleQubitExp
import Theorems.hex_fc.hex_c2.Thm_FowlerLSQC_Canonical_exists_real_orthogonal_diagonalization
import Theorems.hex_ad.hex_7a.Thm_FowlerLSQC_Canonical_O2_special_orthogonal
import Theorems.hex_2c.hex_9f.Thm_FowlerLSQC_Canonical_so4_eq_magic_su2_tensor_su2
import Theorems.hex_75.hex_68.Thm_FowlerLSQC_Canonical_magic_nonlocalGate_diagonal
import Theorems.hex_5b.hex_d7.Thm_FowlerLSQC_Canonical_nonlocalGate_shift_half_pi
import Theorems.hex_5e.hex_7f.Thm_FowlerLSQC_Canonical_nonlocalGate_local_conj

open scoped Kronecker Matrix
open FowlerLSQC.Canonical

/-! ### Basic matrix & unitary helpers -/

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma magicQ_mul_conjTranspose : magicQ * magicQᴴ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_conjTranspose_mul : magicQᴴ * magicQ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq]

private lemma eq_of_magicQ_conj {A B : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (h : magicQᴴ * A * magicQ = magicQᴴ * B * magicQ) : A = B := by
  calc A = (magicQ * magicQᴴ) * A * (magicQ * magicQᴴ) := by
        rw [magicQ_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]
    _ = magicQ * (magicQᴴ * A * magicQ) * magicQᴴ := by simp only [Matrix.mul_assoc]
    _ = magicQ * (magicQᴴ * B * magicQ) * magicQᴴ := by rw [h]
    _ = (magicQ * magicQᴴ) * B * (magicQ * magicQᴴ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [magicQ_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]

private def boolProdEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma det_magicQ_conj (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (magicQᴴ * A * magicQ).det = A.det := by
  let Q' : Matrix (Fin 4) (Fin 4) ℂ := magicQ.submatrix boolProdEquivFin4.symm id
  let A' : Matrix (Fin 4) (Fin 4) ℂ := A.reindex boolProdEquivFin4 boolProdEquivFin4
  have hmul : magicQᴴ * A * magicQ = Q'ᴴ * A' * Q' := by
    ext i j
    simp only [Q', A', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, id_eq]
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
  have hQ' : Q'ᴴ * Q' = 1 := by
    ext i j
    have h := congrFun (congrFun magicQ_conjTranspose_mul i) j
    simp only [Q', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp boolProdEquivFin4.symm] at h
    exact h
  rw [hmul, Matrix.det_mul, Matrix.det_mul, mul_comm (Q'ᴴ.det * A'.det), ← mul_assoc,
    mul_comm Q'.det, ← Matrix.det_mul, hQ', Matrix.det_one, one_mul]
  exact Matrix.det_reindex_self boolProdEquivFin4 A

private lemma norm_det_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) : ‖U.det‖ = 1 := by
  have h1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hd
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hd
  have hsq : ‖U.det‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hd)
  nlinarith [norm_nonneg U.det]

private lemma exists_specialUnitary_smul_four (G : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    ∃ (φ : ℝ) (GS : Matrix (Bool × Bool) (Bool × Bool) ℂ),
      GS ∈ Matrix.specialUnitaryGroup (Bool × Bool) ℂ ∧
      G = Complex.exp ((φ : ℂ) * Complex.I) • GS := by
  have hnorm := norm_det_of_unitary G hG
  set ψ : ℝ := Complex.arg G.det
  have hdet : G.det = Complex.exp ((ψ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I G.det
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set φ : ℝ := ψ / 4
  set GS : Matrix (Bool × Bool) (Bool × Bool) ℂ := Complex.exp ((-(φ : ℂ)) * Complex.I) • G
  have hG_mul : G * Gᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hG
  have hGS_unit : GS ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [GS, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG_mul]
    have hconj : star (Complex.exp (-(φ : ℂ) * Complex.I)) = Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    rw [hconj, ← Complex.exp_add]
    have h0 : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have hGS_det : GS.det = 1 := by
    simp only [GS, Matrix.det_smul, Fintype.card_prod, Fintype.card_bool, hdet]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : (4 : ℂ) * (-(φ : ℂ) * Complex.I) + (ψ : ℂ) * Complex.I = 0 := by
      simp only [φ]; push_cast; ring
    simpa [show ((2 * 2 : ℕ) : ℂ) = 4 by norm_num] using congrArg Complex.exp h0
  refine ⟨φ, GS, ⟨hGS_unit, hGS_det⟩, ?_⟩
  simp only [GS, smul_smul, ← Complex.exp_add]
  have h0 : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

private lemma exists_specialUnitary_smul_two (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ (φ : ℝ) (A : Matrix Bool Bool ℂ),
      A ∈ Matrix.specialUnitaryGroup Bool ℂ ∧
      U = Complex.exp ((φ : ℂ) * Complex.I) • A := by
  have hnorm := norm_det_of_unitary U hU
  set ψ : ℝ := Complex.arg U.det
  have hdet : U.det = Complex.exp ((ψ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I U.det
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set φ : ℝ := ψ / 2
  set A : Matrix Bool Bool ℂ := Complex.exp ((-(φ : ℂ)) * Complex.I) • U
  have hU_mul : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hA_unit : A ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [A, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU_mul]
    have hconj : star (Complex.exp (-(φ : ℂ) * Complex.I)) = Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    rw [hconj, ← Complex.exp_add]
    have h0 : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have hA_det : A.det = 1 := by
    simp only [A, Matrix.det_smul, Fintype.card_bool, hdet]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : (2 : ℂ) * (-(φ : ℂ) * Complex.I) + (ψ : ℂ) * Complex.I = 0 := by
      simp only [φ]; push_cast; ring
    simpa using congrArg Complex.exp h0
  refine ⟨φ, A, ⟨hA_unit, hA_det⟩, ?_⟩
  simp only [A, smul_smul, ← Complex.exp_add]
  have h0 : (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

/-! ### Unitarity of Pauli gates and singleQubitExp -/

private lemma pauliX_mem_unitary : QAlgorithms.pauliX ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma pauliY_mem_unitary : QAlgorithms.pauliY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma pauliZ_mem_unitary : QAlgorithms.pauliZ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b; cases a <;> cases b <;>
    simp [QAlgorithms.pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply]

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

private lemma singleQubitExp_pauliZ_unitary (t : ℝ) :
    singleQubitExp QAlgorithms.pauliZ t ∈ Matrix.unitaryGroup Bool ℂ := by
  have hdiag : singleQubitExp QAlgorithms.pauliZ t =
      Matrix.diagonal (fun a : Bool =>
        if a then Complex.exp (-((t : ℂ) * Complex.I)) else Complex.exp ((t : ℂ) * Complex.I)) := by
    unfold singleQubitExp
    have h1 : (((t : ℂ) * Complex.I) • QAlgorithms.pauliZ) =
        Matrix.diagonal (fun a : Bool => if a then -((t : ℂ) * Complex.I) else (t : ℂ) * Complex.I) := by
      ext a b; cases a <;> cases b <;> simp [QAlgorithms.pauliZ]
    rw [h1, Matrix.exp_diagonal]
    ext a b; cases a <;> cases b <;> simp [Complex.exp_eq_exp_ℂ]
  rw [hdiag, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.exp_conj, ← Complex.exp_add]

private lemma singleQubitExp_pauliX_unitary (t : ℝ) :
    singleQubitExp QAlgorithms.pauliX t ∈ Matrix.unitaryGroup Bool ℂ := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  have hHZH : QAlgorithms.hadamard * QAlgorithms.pauliZ * QAlgorithms.hadamard = QAlgorithms.pauliX := by
    ext a b; cases a <;> cases b <;>
      simp [QAlgorithms.hadamard, QAlgorithms.pauliZ, QAlgorithms.pauliX, Matrix.mul_apply] <;>
      field_simp [hne] <;> ring_nf <;> simp [h2]
  have hH_star : QAlgorithms.hadamardᴴ = QAlgorithms.hadamard := by
    ext a b; cases a <;> cases b <;> simp [QAlgorithms.hadamard, Matrix.conjTranspose_apply]
  have heq : singleQubitExp QAlgorithms.pauliX t =
      QAlgorithms.hadamard * singleQubitExp QAlgorithms.pauliZ t * QAlgorithms.hadamard := by
    unfold singleQubitExp
    rw [exp_units_conj_matrix QAlgorithms.hadamard QAlgorithms.hadamard _
      QAlgorithms.hadamard_mul_self QAlgorithms.hadamard_mul_self,
      Matrix.mul_smul, Matrix.smul_mul, hHZH]
  have hH_unit : QAlgorithms.hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH_star]
    exact QAlgorithms.hadamard_mul_self
  rw [heq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hH_unit (singleQubitExp_pauliZ_unitary t)) hH_unit

private lemma singleQubitExp_pauliY_unitary (t : ℝ) :
    singleQubitExp QAlgorithms.pauliY t ∈ Matrix.unitaryGroup Bool ℂ := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  let uY : Matrix Bool Bool ℂ := QAlgorithms.phaseS * QAlgorithms.hadamard
  have huY1 : uY * uYᴴ = 1 := by
    ext a b; cases a <;> cases b <;>
      simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, Matrix.mul_apply,
        Matrix.conjTranspose_apply] <;>
      field_simp [hne] <;> ring_nf <;> simp [h2, Complex.I_sq]
  have huY2 : uYᴴ * uY = 1 := mul_eq_one_comm.mp huY1
  have huYZ : uY * QAlgorithms.pauliZ * uYᴴ = QAlgorithms.pauliY := by
    ext a b; cases a <;> cases b <;>
      simp [uY, QAlgorithms.phaseS, QAlgorithms.hadamard, QAlgorithms.pauliZ, QAlgorithms.pauliY,
        Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      field_simp [hne] <;> ring_nf <;> simp [h2]
  have heq : singleQubitExp QAlgorithms.pauliY t =
      uY * singleQubitExp QAlgorithms.pauliZ t * uYᴴ := by
    unfold singleQubitExp
    rw [exp_units_conj_matrix uY uYᴴ _ huY1 huY2, Matrix.mul_smul, Matrix.smul_mul, huYZ]
  have huY_unit : uY ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; exact huY1
  have huYH_unit : uYᴴ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact huY2
  rw [heq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ huY_unit (singleQubitExp_pauliZ_unitary t)) huYH_unit

/-! ### Reduction of `θ` into the Weyl chamber using M5 and M6 -/

private def HasDecomp (G : Matrix (Bool × Bool) (Bool × Bool) ℂ) (θ : Fin 3 → ℝ) : Prop :=
  ∃ G1A G1B G2A G2B : Matrix.unitaryGroup Bool ℂ,
    IsCanonicalDecomposition G G1A G1B G2A G2B θ

private lemma hasDecomp_of_left_mul {G : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    {θ θ' : Fin 3 → ℝ} (h : HasDecomp G θ)
    (α : ℝ) (UA UB : Matrix.unitaryGroup Bool ℂ)
    (heq : nonlocalGate θ = Complex.exp ((α : ℂ) * Complex.I) •
      (((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ)) * nonlocalGate θ')) :
    HasDecomp G θ' := by
  rcases h with ⟨G1A, G1B, G2A, G2B, φ, hG⟩
  refine ⟨G1A, G1B, G2A * UA, G2B * UB, φ + α, ?_⟩
  rw [hG, heq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.exp_add]
  have hphase : (φ : ℂ) * Complex.I + (α : ℂ) * Complex.I = ((φ + α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hphase]
  congr 1
  simp only [Submonoid.coe_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

private lemma hasDecomp_of_conj {G : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    {θ θ' : Fin 3 → ℝ} (h : HasDecomp G θ)
    (UA UB : Matrix.unitaryGroup Bool ℂ)
    (heq : nonlocalGate θ' =
      ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ)) * nonlocalGate θ *
        ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))ᴴ) :
    HasDecomp G θ' := by
  rcases h with ⟨G1A, G1B, G2A, G2B, φ, hG⟩
  have hUA1 : (UA : Matrix Bool Bool ℂ) * (UA : Matrix Bool Bool ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UA.2
  have hUA2 : (UA : Matrix Bool Bool ℂ)ᴴ * (UA : Matrix Bool Bool ℂ) = 1 :=
    mul_eq_one_comm.mp hUA1
  have hUB1 : (UB : Matrix Bool Bool ℂ) * (UB : Matrix Bool Bool ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UB.2
  have hUB2 : (UB : Matrix Bool Bool ℂ)ᴴ * (UB : Matrix Bool Bool ℂ) = 1 :=
    mul_eq_one_comm.mp hUB1
  have hkH : ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))ᴴ =
      (UA : Matrix Bool Bool ℂ)ᴴ ⊗ₖ (UB : Matrix Bool Bool ℂ)ᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hk1 : ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))ᴴ *
      ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ)) = 1 := by
    rw [hkH, ← Matrix.mul_kronecker_mul, hUA2, hUB2, Matrix.one_kronecker_one]
  have htheta : nonlocalGate θ =
      ((UA : Matrix Bool Bool ℂ)ᴴ ⊗ₖ (UB : Matrix Bool Bool ℂ)ᴴ) * nonlocalGate θ' *
        ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ)) := by
    rw [heq, ← hkH]
    calc nonlocalGate θ
        = 1 * nonlocalGate θ * 1 := by simp
      _ = (((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))ᴴ *
            ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))) * nonlocalGate θ *
          (((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))ᴴ *
            ((UA : Matrix Bool Bool ℂ) ⊗ₖ (UB : Matrix Bool Bool ℂ))) := by rw [hk1]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine ⟨UA * G1A, UB * G1B, G2A * UA⁻¹, G2B * UB⁻¹, φ, ?_⟩
  rw [hG, htheta]
  congr 1
  have hinvA : ((UA⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) =
      (UA : Matrix Bool Bool ℂ)ᴴ := rfl
  have hinvB : ((UB⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) =
      (UB : Matrix Bool Bool ℂ)ᴴ := rfl
  simp only [Submonoid.coe_mul, hinvA, hinvB, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]

private lemma exp_I_pi_div_two : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I]; simp

private lemma exp_neg_I_pi_div_two :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I]; simp

private lemma vec3_eta (θ : Fin 3 → ℝ) : ![θ 0, θ 1, θ 2] = θ := by
  ext i; fin_cases i <;> rfl

private lemma hasDecomp_shift0_pos {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0 + Real.pi / 2, θ 1, θ 2] := by
  have hm := (nonlocalGate_shift_half_pi ![θ 0 + Real.pi / 2, θ 1, θ 2]).2.1
  have hvec : ![![θ 0 + Real.pi / 2, θ 1, θ 2] 0 - Real.pi / 2,
      ![θ 0 + Real.pi / 2, θ 1, θ 2] 1, ![θ 0 + Real.pi / 2, θ 1, θ 2] 2] = θ := by
    ext i; fin_cases i <;> simp
  rw [hvec, ← exp_neg_I_pi_div_two] at hm
  exact hasDecomp_of_left_mul h (-(Real.pi / 2)) ⟨_, pauliX_mem_unitary⟩ ⟨_, pauliX_mem_unitary⟩ hm

private lemma hasDecomp_shift0_neg {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0 - Real.pi / 2, θ 1, θ 2] := by
  have hm := (nonlocalGate_shift_half_pi ![θ 0 - Real.pi / 2, θ 1, θ 2]).1
  have hvec : ![![θ 0 - Real.pi / 2, θ 1, θ 2] 0 + Real.pi / 2,
      ![θ 0 - Real.pi / 2, θ 1, θ 2] 1, ![θ 0 - Real.pi / 2, θ 1, θ 2] 2] = θ := by
    ext i; fin_cases i <;> simp
  rw [hvec, ← exp_I_pi_div_two] at hm
  exact hasDecomp_of_left_mul h (Real.pi / 2) ⟨_, pauliX_mem_unitary⟩ ⟨_, pauliX_mem_unitary⟩ hm

private lemma hasDecomp_shift1_pos {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0, θ 1 + Real.pi / 2, θ 2] := by
  have hm := (nonlocalGate_shift_half_pi ![θ 0, θ 1 + Real.pi / 2, θ 2]).2.2.2.1
  have hvec : ![![θ 0, θ 1 + Real.pi / 2, θ 2] 0,
      ![θ 0, θ 1 + Real.pi / 2, θ 2] 1 - Real.pi / 2, ![θ 0, θ 1 + Real.pi / 2, θ 2] 2] = θ := by
    ext i; fin_cases i <;> simp
  rw [hvec, ← exp_neg_I_pi_div_two] at hm
  exact hasDecomp_of_left_mul h (-(Real.pi / 2)) ⟨_, pauliY_mem_unitary⟩ ⟨_, pauliY_mem_unitary⟩ hm

private lemma hasDecomp_shift1_neg {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0, θ 1 - Real.pi / 2, θ 2] := by
  have hm := (nonlocalGate_shift_half_pi ![θ 0, θ 1 - Real.pi / 2, θ 2]).2.2.1
  have hvec : ![![θ 0, θ 1 - Real.pi / 2, θ 2] 0,
      ![θ 0, θ 1 - Real.pi / 2, θ 2] 1 + Real.pi / 2, ![θ 0, θ 1 - Real.pi / 2, θ 2] 2] = θ := by
    ext i; fin_cases i <;> simp
  rw [hvec, ← exp_I_pi_div_two] at hm
  exact hasDecomp_of_left_mul h (Real.pi / 2) ⟨_, pauliY_mem_unitary⟩ ⟨_, pauliY_mem_unitary⟩ hm

private lemma hasDecomp_shift2_pos {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0, θ 1, θ 2 + Real.pi / 2] := by
  have hm := (nonlocalGate_shift_half_pi ![θ 0, θ 1, θ 2 + Real.pi / 2]).2.2.2.2.2
  have hvec : ![![θ 0, θ 1, θ 2 + Real.pi / 2] 0, ![θ 0, θ 1, θ 2 + Real.pi / 2] 1,
      ![θ 0, θ 1, θ 2 + Real.pi / 2] 2 - Real.pi / 2] = θ := by
    ext i; fin_cases i <;> simp
  rw [hvec, ← exp_neg_I_pi_div_two] at hm
  exact hasDecomp_of_left_mul h (-(Real.pi / 2)) ⟨_, pauliZ_mem_unitary⟩ ⟨_, pauliZ_mem_unitary⟩ hm

private lemma hasDecomp_shift2_neg {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0, θ 1, θ 2 - Real.pi / 2] := by
  have hm := (nonlocalGate_shift_half_pi ![θ 0, θ 1, θ 2 - Real.pi / 2]).2.2.2.2.1
  have hvec : ![![θ 0, θ 1, θ 2 - Real.pi / 2] 0, ![θ 0, θ 1, θ 2 - Real.pi / 2] 1,
      ![θ 0, θ 1, θ 2 - Real.pi / 2] 2 + Real.pi / 2] = θ := by
    ext i; fin_cases i <;> simp
  rw [hvec, ← exp_I_pi_div_two] at hm
  exact hasDecomp_of_left_mul h (Real.pi / 2) ⟨_, pauliZ_mem_unitary⟩ ⟨_, pauliZ_mem_unitary⟩ hm

private lemma hasDecomp_shift0_int {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) (k : ℤ) : HasDecomp G ![θ 0 + (k : ℝ) * (Real.pi / 2), θ 1, θ 2] := by
  induction k using Int.induction_on with
  | zero => simpa [vec3_eta] using h
  | succ n ih =>
    have h1 := hasDecomp_shift0_pos ih
    convert h1 using 1; ext i; fin_cases i <;> simp <;> ring
  | pred n ih =>
    have h1 := hasDecomp_shift0_neg ih
    convert h1 using 1; ext i; fin_cases i <;> simp <;> ring

private lemma hasDecomp_shift1_int {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) (k : ℤ) : HasDecomp G ![θ 0, θ 1 + (k : ℝ) * (Real.pi / 2), θ 2] := by
  induction k using Int.induction_on with
  | zero => simpa [vec3_eta] using h
  | succ n ih =>
    have h1 := hasDecomp_shift1_pos ih
    convert h1 using 1; ext i; fin_cases i <;> simp <;> ring
  | pred n ih =>
    have h1 := hasDecomp_shift1_neg ih
    convert h1 using 1; ext i; fin_cases i <;> simp <;> ring

private lemma hasDecomp_shift2_int {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) (k : ℤ) : HasDecomp G ![θ 0, θ 1, θ 2 + (k : ℝ) * (Real.pi / 2)] := by
  induction k using Int.induction_on with
  | zero => simpa [vec3_eta] using h
  | succ n ih =>
    have h1 := hasDecomp_shift2_pos ih
    convert h1 using 1; ext i; fin_cases i <;> simp <;> ring
  | pred n ih =>
    have h1 := hasDecomp_shift2_neg ih
    convert h1 using 1; ext i; fin_cases i <;> simp <;> ring

private lemma hasDecomp_swap01 {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 1, θ 0, θ 2] :=
  hasDecomp_of_conj h ⟨_, singleQubitExp_pauliZ_unitary _⟩ ⟨_, singleQubitExp_pauliZ_unitary _⟩
    (nonlocalGate_local_conj θ).1

private lemma hasDecomp_swap02 {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 2, θ 1, θ 0] :=
  hasDecomp_of_conj h ⟨_, singleQubitExp_pauliY_unitary _⟩ ⟨_, singleQubitExp_pauliY_unitary _⟩
    (nonlocalGate_local_conj θ).2.1

private lemma hasDecomp_swap12 {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![θ 0, θ 2, θ 1] :=
  hasDecomp_of_conj h ⟨_, singleQubitExp_pauliX_unitary _⟩ ⟨_, singleQubitExp_pauliX_unitary _⟩
    (nonlocalGate_local_conj θ).2.2.1

private lemma hasDecomp_neg01 {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![-θ 0, -θ 1, θ 2] := by
  have h1 := hasDecomp_of_conj (hasDecomp_swap01 h)
    ⟨_, singleQubitExp_pauliZ_unitary _⟩ ⟨_, singleQubitExp_pauliZ_unitary _⟩
    (nonlocalGate_local_conj ![θ 1, θ 0, θ 2]).2.2.2.1
  convert h1 using 1; ext i; fin_cases i <;> simp

private lemma hasDecomp_neg02 {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ : Fin 3 → ℝ}
    (h : HasDecomp G θ) : HasDecomp G ![-θ 0, θ 1, -θ 2] := by
  have h1 := hasDecomp_of_conj (hasDecomp_swap02 h)
    ⟨_, singleQubitExp_pauliY_unitary _⟩ ⟨_, singleQubitExp_pauliY_unitary _⟩
    (nonlocalGate_local_conj ![θ 2, θ 1, θ 0]).2.2.2.2.1
  convert h1 using 1; ext i; fin_cases i <;> simp

private lemma exists_shift_to_quarter_pi (x : ℝ) :
    ∃ k : ℤ, |x + (k : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4 := by
  have hpi : 0 < Real.pi / 2 := by positivity
  let m : ℤ := ⌊x / (Real.pi / 2) + 1 / 2⌋
  refine ⟨-m, ?_⟩
  have h1 : (m : ℝ) ≤ x / (Real.pi / 2) + 1 / 2 := Int.floor_le _
  have h2 : x / (Real.pi / 2) + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : -(1 / 2 : ℝ) * (Real.pi / 2) ≤ (x / (Real.pi / 2) - m) * (Real.pi / 2) := by
    nlinarith
  have h4 : (x / (Real.pi / 2) - m) * (Real.pi / 2) ≤ (1 / 2 : ℝ) * (Real.pi / 2) := by
    nlinarith
  have hsimp : (x / (Real.pi / 2) - m) * (Real.pi / 2) = x + ((-m : ℤ) : ℝ) * (Real.pi / 2) := by
    have hne : Real.pi / 2 ≠ 0 := hpi.ne'
    push_cast
    field_simp [hne]
    ring
  rw [hsimp] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma reduce_to_chamber {G : Matrix (Bool × Bool) (Bool × Bool) ℂ} {θ0 : Fin 3 → ℝ}
    (h0 : HasDecomp G θ0) : ∃ θ : Fin 3 → ℝ, InChamber θ ∧ HasDecomp G θ := by
  -- Step 1: shift all three coordinates into [-π/4, π/4]
  obtain ⟨k0, hk0⟩ := exists_shift_to_quarter_pi (θ0 0)
  obtain ⟨k1, hk1⟩ := exists_shift_to_quarter_pi (θ0 1)
  obtain ⟨k2, hk2⟩ := exists_shift_to_quarter_pi (θ0 2)
  have h1 : HasDecomp G ![θ0 0 + (k0 : ℝ) * (Real.pi / 2),
      θ0 1 + (k1 : ℝ) * (Real.pi / 2), θ0 2 + (k2 : ℝ) * (Real.pi / 2)] := by
    have ha := hasDecomp_shift0_int h0 k0
    have hb := hasDecomp_shift1_int ha k1
    have hc := hasDecomp_shift2_int hb k2
    convert hc using 1; ext i; fin_cases i <;> simp
  -- Step 2: sort by absolute value
  have hsort : ∀ θ : Fin 3 → ℝ, HasDecomp G θ →
      (∀ i, |θ i| ≤ Real.pi / 4) →
      ∃ θ' : Fin 3 → ℝ, HasDecomp G θ' ∧
        (∀ i, |θ' i| ≤ Real.pi / 4) ∧ |θ' 1| ≤ |θ' 0| ∧ |θ' 2| ≤ |θ' 1| := by
    intro θ hθ hbd
    have hstep1 : ∃ a : Fin 3 → ℝ, HasDecomp G a ∧ (∀ i, |a i| ≤ Real.pi / 4) ∧ |a 1| ≤ |a 0| := by
      by_cases hle : |θ 1| ≤ |θ 0|
      · exact ⟨θ, hθ, hbd, hle⟩
      · refine ⟨![θ 1, θ 0, θ 2], hasDecomp_swap01 hθ, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [hbd]
        · simp; linarith
    obtain ⟨a, ha, habd, ha01⟩ := hstep1
    have hstep2 : ∃ b : Fin 3 → ℝ, HasDecomp G b ∧ (∀ i, |b i| ≤ Real.pi / 4) ∧
        |b 2| ≤ |b 1| ∧ |b 2| ≤ |b 0| := by
      by_cases hle : |a 2| ≤ |a 1|
      · exact ⟨a, ha, habd, hle, le_trans hle ha01⟩
      · refine ⟨![a 0, a 2, a 1], hasDecomp_swap12 ha, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp [habd]
        · simp; linarith
        · simp [ha01]
    obtain ⟨b, hb, hbbd, hb12, hb02⟩ := hstep2
    by_cases hle : |b 1| ≤ |b 0|
    · exact ⟨b, hb, hbbd, hle, hb12⟩
    · refine ⟨![b 1, b 0, b 2], hasDecomp_swap01 hb, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hbbd]
      · simp; linarith
      · simp [hb02]
  obtain ⟨s, hs, hsbd, hs01, hs12⟩ := hsort _ h1 (by intro i; fin_cases i <;> simp [hk0, hk1, hk2])
  -- Step 3: make s 1 ≥ 0 and s 2 ≥ 0 via double negations
  have hpos1 : ∃ t : Fin 3 → ℝ, HasDecomp G t ∧ (∀ i, |t i| ≤ Real.pi / 4) ∧
      |t 1| ≤ |t 0| ∧ |t 2| ≤ |t 1| ∧ 0 ≤ t 1 := by
    by_cases hle : 0 ≤ s 1
    · exact ⟨s, hs, hsbd, hs01, hs12, hle⟩
    · refine ⟨![-s 0, -s 1, s 2], hasDecomp_neg01 hs, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hsbd]
      · simp [hs01]
      · simp [hs12]
      · simp; linarith
  obtain ⟨t, ht, htbd, ht01, ht12, ht1⟩ := hpos1
  have hpos2 : ∃ u : Fin 3 → ℝ, HasDecomp G u ∧ (∀ i, |u i| ≤ Real.pi / 4) ∧
      |u 1| ≤ |u 0| ∧ |u 2| ≤ |u 1| ∧ 0 ≤ u 1 ∧ 0 ≤ u 2 := by
    by_cases hle : 0 ≤ t 2
    · exact ⟨t, ht, htbd, ht01, ht12, ht1, hle⟩
    · refine ⟨![-t 0, t 1, -t 2], hasDecomp_neg02 ht, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [htbd]
      · simp [ht01]
      · simp [ht12]
      · simp [ht1]
      · simp; linarith
  obtain ⟨u, hu, hubd, hu01, hu12, hu1, hu2⟩ := hpos2
  have hu0bd : |u 0| ≤ Real.pi / 4 := hubd 0
  have hu1bd : |u 1| ≤ Real.pi / 4 := hubd 1
  rw [abs_of_nonneg hu1] at hu01 hu12 hu1bd
  rw [abs_of_nonneg hu2] at hu12
  -- Step 4: handle sign of u 0
  by_cases h0pos : 0 ≤ u 0
  · rw [abs_of_nonneg h0pos] at hu01 hu0bd
    refine ⟨u, ⟨hu01, by linarith, hu12, hu2, fun _ => by linarith⟩, hu⟩
  · push_neg at h0pos
    rw [abs_of_neg h0pos] at hu01 hu0bd
    by_cases h2zero : u 2 = 0
    · refine ⟨![-u 0, u 1, -u 2], ?_, hasDecomp_neg02 hu⟩
      simp only [InChamber, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, h2zero, neg_zero]
      exact ⟨hu01, by linarith, by linarith, le_rfl, fun _ => by linarith⟩
    · refine ⟨![u 0 + Real.pi / 2, u 1, u 2], ?_, hasDecomp_shift0_pos hu⟩
      simp only [InChamber, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by linarith, by linarith, hu12, hu2, fun h => absurd h h2zero⟩

/-! ### Uniqueness in the Weyl chamber -/

private noncomputable def eigZ (θ : Fin 3 → ℝ) : Fin 4 → ℂ :=
  ![Complex.exp (2 * Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2)),
    Complex.exp (2 * Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2)),
    Complex.exp (-(2 * Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2))),
    Complex.exp (2 * Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2))]

private lemma multiset_pair_eq_of_sorted {a b c a' b' c' : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hab' : a' ≤ b') (hbc' : b' ≤ c')
    (hm : ({a, a, b, b, c, c} : Multiset ℝ) = {a', a', b', b', c', c'}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have ha_eq : a = a' := by
    have ha_in : a ∈ ({a', a', b', b', c', c'} : Multiset ℝ) := by
      rw [← hm]; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, true_or]
    have ha'_in : a' ∈ ({a, a, b, b, c, c} : Multiset ℝ) := by
      rw [hm]; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, true_or]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha_in ha'_in
    have h1 : a' ≤ a := by rcases ha_in with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    have h2 : a ≤ a' := by rcases ha'_in with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    linarith
  subst ha_eq
  have hm2 : ({b, b, c, c} : Multiset ℝ) = {b', b', c', c'} := by
    simp only [Multiset.insert_eq_cons] at hm ⊢
    exact (Multiset.cons_inj_right a).mp ((Multiset.cons_inj_right a).mp hm)
  have hb_eq : b = b' := by
    have hb_in : b ∈ ({b', b', c', c'} : Multiset ℝ) := by
      rw [← hm2]; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, true_or]
    have hb'_in : b' ∈ ({b, b, c, c} : Multiset ℝ) := by
      rw [hm2]; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, true_or]
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hb_in hb'_in
    have h1 : b' ≤ b := by rcases hb_in with rfl | rfl | rfl | rfl <;> linarith
    have h2 : b ≤ b' := by rcases hb'_in with rfl | rfl | rfl | rfl <;> linarith
    linarith
  subst hb_eq
  have hm3 : ({c, c} : Multiset ℝ) = {c', c'} := by
    simp only [Multiset.insert_eq_cons] at hm2 ⊢
    exact (Multiset.cons_inj_right b).mp ((Multiset.cons_inj_right b).mp hm2)
  have hc_in : c ∈ ({c', c'} : Multiset ℝ) := by
    rw [← hm3]; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, true_or]
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc_in
  have hc_eq : c = c' := by rcases hc_in with rfl | rfl <;> rfl
  exact ⟨rfl, rfl, hc_eq⟩

private lemma powersetCard_two_four {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α).powersetCard 2 =
      {{a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}} := by
  change (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 : Multiset α).powersetCard 2 =
    (a ::ₘ b ::ₘ 0) ::ₘ (a ::ₘ c ::ₘ 0) ::ₘ (a ::ₘ d ::ₘ 0) ::ₘ
    (b ::ₘ c ::ₘ 0) ::ₘ (b ::ₘ d ::ₘ 0) ::ₘ (c ::ₘ d ::ₘ 0) ::ₘ 0
  simp only [Multiset.powersetCard_cons, Multiset.powersetCard_one, Multiset.powersetCard_zero_left,
    Multiset.powersetCard_zero_right, Multiset.map_add, Multiset.map_cons, Multiset.map_singleton,
    Multiset.map_zero, Multiset.add_zero, Multiset.zero_add]
  simp only [← Multiset.singleton_add]
  abel

private lemma pairCos_eigZ (θ : Fin 3 → ℝ) :
    ((Finset.univ.val.map (eigZ θ)).powersetCard 2).map (fun p => (p.prod).re) =
      {Real.cos (4 * θ 0), Real.cos (4 * θ 0),
       Real.cos (4 * θ 1), Real.cos (4 * θ 1),
       Real.cos (4 * θ 2), Real.cos (4 * θ 2)} := by
  have huniv : (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} := by decide
  rw [huniv]
  have hmap4 : Multiset.map (eigZ θ) ({0, 1, 2, 3} : Multiset (Fin 4)) =
      {eigZ θ 0, eigZ θ 1, eigZ θ 2, eigZ θ 3} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [hmap4, powersetCard_two_four]
  have hcos_exp : ∀ x : ℝ, (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := fun x => by
    rw [Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h01 : (eigZ θ 0 * eigZ θ 1).re = Real.cos (4 * θ 2) := by
    simp only [eigZ, Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add]
    rw [show 2 * Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + 2 * Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) =
        ((4 * θ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, hcos_exp]
  have h23 : (eigZ θ 2 * eigZ θ 3).re = Real.cos (4 * θ 2) := by
    simp only [eigZ, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ← Complex.exp_add]
    rw [show -(2 * Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + 2 * Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) =
        ((-(4 * θ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, hcos_exp, Real.cos_neg]
  have h02 : (eigZ θ 0 * eigZ θ 2).re = Real.cos (4 * θ 1) := by
    simp only [eigZ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      ← Complex.exp_add]
    rw [show 2 * Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + -(2 * Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) =
        ((-(4 * θ 1) : ℝ) : ℂ) * Complex.I by push_cast; ring, hcos_exp, Real.cos_neg]
  have h13 : (eigZ θ 1 * eigZ θ 3).re = Real.cos (4 * θ 1) := by
    simp only [eigZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, ← Complex.exp_add]
    rw [show 2 * Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + 2 * Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) =
        ((4 * θ 1 : ℝ) : ℂ) * Complex.I by push_cast; ring, hcos_exp]
  have h03 : (eigZ θ 0 * eigZ θ 3).re = Real.cos (4 * θ 0) := by
    simp only [eigZ, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ← Complex.exp_add]
    rw [show 2 * Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + 2 * Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) =
        ((4 * θ 0 : ℝ) : ℂ) * Complex.I by push_cast; ring, hcos_exp]
  have h12 : (eigZ θ 1 * eigZ θ 2).re = Real.cos (4 * θ 0) := by
    simp only [eigZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ← Complex.exp_add]
    rw [show 2 * Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) + -(2 * Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) =
        ((-(4 * θ 0) : ℝ) : ℂ) * Complex.I by push_cast; ring, hcos_exp, Real.cos_neg]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, h01, h02, h03, h12, h13, h23]
  simp only [← Multiset.singleton_add]
  abel

private lemma sum_eigZ_eq (θ : Fin 3 → ℝ) :
    (∑ k : Fin 4, eigZ θ k).re = 4 * Real.cos (2 * θ 0) * Real.cos (2 * θ 1) * Real.cos (2 * θ 2) ∧
    (∑ k : Fin 4, eigZ θ k).im = 4 * Real.sin (2 * θ 0) * Real.sin (2 * θ 1) * Real.sin (2 * θ 2) := by
  have hre : ∀ x : ℝ, (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := fun x => by
    rw [Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : ∀ x : ℝ, (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x := fun x => by
    rw [Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h0 : eigZ θ 0 = Complex.exp (((2 * θ 0 - 2 * θ 1 + 2 * θ 2 : ℝ) : ℂ) * Complex.I) := by
    simp only [eigZ, Matrix.cons_val_zero]; congr 1; push_cast; ring
  have h1 : eigZ θ 1 = Complex.exp (((-(2 * θ 0) + 2 * θ 1 + 2 * θ 2 : ℝ) : ℂ) * Complex.I) := by
    simp only [eigZ, Matrix.cons_val_one, Matrix.head_cons]; congr 1; push_cast; ring
  have h2 : eigZ θ 2 = Complex.exp (((-(2 * θ 0) - 2 * θ 1 - 2 * θ 2 : ℝ) : ℂ) * Complex.I) := by
    simp only [eigZ, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; congr 1; push_cast; ring
  have h3 : eigZ θ 3 = Complex.exp (((2 * θ 0 + 2 * θ 1 - 2 * θ 2 : ℝ) : ℂ) * Complex.I) := by
    simp only [eigZ, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; congr 1; push_cast; ring
  simp only [Fin.sum_univ_four, Complex.add_re, Complex.add_im, h0, h1, h2, h3, hre, him]
  constructor
  · simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]
    ring
  · simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.cos_neg, Real.sin_neg]
    ring

private lemma chamber_cos_sorted {θ : Fin 3 → ℝ} (h : InChamber θ) :
    Real.cos (4 * θ 0) ≤ Real.cos (4 * θ 1) ∧ Real.cos (4 * θ 1) ≤ Real.cos (4 * θ 2) := by
  obtain ⟨h10, h01, h21, h20, _⟩ := h
  have h41_le_pi : 4 * θ 1 ≤ Real.pi := by linarith
  have h42_le_41 : 4 * θ 2 ≤ 4 * θ 1 := by linarith
  have h42_nonneg : 0 ≤ 4 * θ 2 := by linarith
  have h41_nonneg : 0 ≤ 4 * θ 1 := by linarith
  constructor
  · by_cases hpi : 4 * θ 0 ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn ⟨h41_nonneg, h41_le_pi⟩ ⟨by linarith, hpi⟩ (by linarith)
    · push_neg at hpi
      have hsym : Real.cos (4 * θ 0) = Real.cos (2 * Real.pi - 4 * θ 0) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      exact Real.strictAntiOn_cos.antitoneOn ⟨h41_nonneg, h41_le_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  · exact Real.strictAntiOn_cos.antitoneOn ⟨h42_nonneg, by linarith⟩ ⟨h41_nonneg, h41_le_pi⟩ h42_le_41

private lemma cos_eq_in_zero_two_pi {x y : ℝ}
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2 * Real.pi) (hy0 : 0 ≤ y) (hy2 : y ≤ 2 * Real.pi)
    (hcos : Real.cos x = Real.cos y) :
    x = y ∨ y = 2 * Real.pi - x := by
  by_cases hxp : x ≤ Real.pi <;> by_cases hyp : y ≤ Real.pi
  · left; exact Real.injOn_cos ⟨hx0, hxp⟩ ⟨hy0, hyp⟩ hcos
  · right
    have h1 : Real.cos x = Real.cos (2 * Real.pi - y) := by rw [Real.cos_two_pi_sub]; exact hcos
    have h2 : x = 2 * Real.pi - y := Real.injOn_cos ⟨hx0, hxp⟩ ⟨by linarith, by linarith⟩ h1
    linarith
  · right
    have h1 : Real.cos (2 * Real.pi - x) = Real.cos y := by rw [Real.cos_two_pi_sub]; exact hcos
    exact (Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨hy0, hyp⟩ h1).symm
  · left
    have h1 : Real.cos (2 * Real.pi - x) = Real.cos (2 * Real.pi - y) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]; exact hcos
    have h2 : 2 * Real.pi - x = 2 * Real.pi - y :=
      Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
    linarith

private lemma chamber_unique_of_multiset {θ θ' : Fin 3 → ℝ}
    (hθ : InChamber θ) (hθ' : InChamber θ')
    (s : ℂ) (hs : s = 1 ∨ s = -1)
    (hm : Finset.univ.val.map (eigZ θ') = Finset.univ.val.map (fun k => s * eigZ θ k)) :
    θ' = θ := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpair_eq : ((Finset.univ.val.map (eigZ θ')).powersetCard 2).map (fun p => (p.prod).re) =
      ((Finset.univ.val.map (eigZ θ)).powersetCard 2).map (fun p => (p.prod).re) := by
    have hmap : Finset.univ.val.map (fun k => s * eigZ θ k) =
        (Finset.univ.val.map (eigZ θ)).map (fun z => s * z) := by
      rw [Multiset.map_map]; rfl
    rw [hm, hmap, Multiset.powersetCard_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    have hcard : Multiset.card p = 2 := (Multiset.mem_powersetCard.mp hp).2
    rcases Multiset.card_eq_two.mp hcard with ⟨x, y, rfl⟩
    simp only [Function.comp_apply, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    have : s * x * (s * y) = (s * s) * (x * y) := by ring
    rw [this, hs2, one_mul]
  rw [pairCos_eigZ θ', pairCos_eigZ θ] at hpair_eq
  obtain ⟨hc01, hc12⟩ := chamber_cos_sorted hθ
  obtain ⟨hc01', hc12'⟩ := chamber_cos_sorted hθ'
  obtain ⟨hcos0, hcos1, hcos2⟩ := multiset_pair_eq_of_sorted hc01' hc12' hc01 hc12 hpair_eq
  obtain ⟨h10, h01, h21, h20, hzero⟩ := hθ
  obtain ⟨h10', h01', h21', h20', hzero'⟩ := hθ'
  have hθ2 : θ' 2 = θ 2 := by
    have h := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos2
    linarith
  have hθ1 : θ' 1 = θ 1 := by
    have h := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos1
    linarith
  have hθ0_cases : θ' 0 = θ 0 ∨ θ' 0 = Real.pi / 2 - θ 0 := by
    have h := cos_eq_in_zero_two_pi (by linarith) (by linarith) (by linarith) (by linarith) hcos0
    rcases h with h | h
    · left; linarith
    · right; linarith
  have hθ0 : θ' 0 = θ 0 := by
    rcases hθ0_cases with h | hrefl
    · exact h
    · by_cases hz : θ 2 = 0
      · have hle := hzero hz
        have hle' := hzero' (by rw [hθ2, hz])
        linarith
      · have hzpos : 0 < θ 2 := lt_of_le_of_ne h20 (Ne.symm hz)
        -- Use trace sum: ∑ eigZ θ' = s * ∑ eigZ θ
        have hsum_eq : ∑ k : Fin 4, eigZ θ' k = s * ∑ k : Fin 4, eigZ θ k := by
          have h1 := congrArg Multiset.sum hm
          have hL : (Finset.univ.val.map (eigZ θ')).sum = ∑ k : Fin 4, eigZ θ' k := rfl
          have hR : (Finset.univ.val.map (fun k => s * eigZ θ k)).sum =
              s * ∑ k : Fin 4, eigZ θ k := by
            change ∑ k : Fin 4, s * eigZ θ k = s * ∑ k : Fin 4, eigZ θ k
            rw [Finset.mul_sum]
          rw [hL, hR] at h1
          exact h1
        obtain ⟨hre, him⟩ := sum_eigZ_eq θ
        obtain ⟨hre', him'⟩ := sum_eigZ_eq θ'
        have hcos_refl : Real.cos (2 * θ' 0) = -Real.cos (2 * θ 0) := by
          rw [hrefl, show 2 * (Real.pi / 2 - θ 0) = Real.pi - 2 * θ 0 by ring, Real.cos_pi_sub]
        have hsin_refl : Real.sin (2 * θ' 0) = Real.sin (2 * θ 0) := by
          rw [hrefl, show 2 * (Real.pi / 2 - θ 0) = Real.pi - 2 * θ 0 by ring, Real.sin_pi_sub]
        rcases hs with rfl | rfl
        · -- s = 1: Re(σ₁(θ')) = Re(σ₁(θ)) ⇒ cos(2θ₀) cos(2θ₁) cos(2θ₂) = 0
          have hre_eq := congrArg Complex.re hsum_eq
          rw [one_mul, hre', hre, hcos_refl, hθ1, hθ2] at hre_eq
          have hprod0 : Real.cos (2 * θ 0) * Real.cos (2 * θ 1) * Real.cos (2 * θ 2) = 0 := by
            linarith
          by_cases h1pi4 : θ 1 = Real.pi / 4
          · linarith
          · have h1lt : θ 1 < Real.pi / 4 := lt_of_le_of_ne (by linarith) h1pi4
            have hcos1_pos : 0 < Real.cos (2 * θ 1) :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
            have hcos2_pos : 0 < Real.cos (2 * θ 2) :=
              Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
            have hcos0_zero : Real.cos (2 * θ 0) = 0 := by
              rcases mul_eq_zero.mp hprod0 with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1 | h2
                · exact h1
                · linarith
              · linarith
            have h2θ0 : 2 * θ 0 = Real.pi / 2 := by
              have hcos_eq : Real.cos (2 * θ 0) = Real.cos (Real.pi / 2) := by
                rw [hcos0_zero, Real.cos_pi_div_two]
              exact Real.injOn_cos ⟨by linarith, by linarith⟩
                ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq
            linarith
        · -- s = -1: Im(σ₁(θ')) = -Im(σ₁(θ)) ⇒ sin(2θ₀) sin(2θ₁) sin(2θ₂) = 0, impossible since > 0
          have him_eq := congrArg Complex.im hsum_eq
          rw [neg_one_mul, Complex.neg_im, him', him, hsin_refl, hθ1, hθ2] at him_eq
          have hsin0_pos : 0 < Real.sin (2 * θ 0) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hsin1_pos : 0 < Real.sin (2 * θ 1) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hsin2_pos : 0 < Real.sin (2 * θ 2) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hprod_pos : 0 < 4 * Real.sin (2 * θ 0) * Real.sin (2 * θ 1) * Real.sin (2 * θ 2) := by
            positivity
          linarith
  ext i
  fin_cases i <;> assumption

private lemma det_nonlocalGate (θ : Fin 3 → ℝ) : (nonlocalGate θ).det = 1 := by
  rw [← det_magicQ_conj, magic_nonlocalGate_diagonal, Matrix.det_diagonal]
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ← Complex.exp_add]
  have h0 : Complex.I * ((θ 0 : ℂ) - θ 1 + θ 2) + Complex.I * (-(θ 0 : ℂ) + θ 1 + θ 2) +
      -(Complex.I * ((θ 0 : ℂ) + θ 1 + θ 2)) + Complex.I * ((θ 0 : ℂ) + θ 1 - θ 2) = 0 := by ring
  rw [h0, Complex.exp_zero]

private lemma multiset_eq_of_diagonal_similar (d1 d2 : Fin 4 → ℂ)
    (P : Matrix (Fin 4) (Fin 4) ℂ) (hP1 : P * Pᵀ = 1) (hP2 : Pᵀ * P = 1)
    (hsim : Matrix.diagonal d1 = Pᵀ * Matrix.diagonal d2 * P) :
    Finset.univ.val.map d1 = Finset.univ.val.map d2 := by
  have hcp : (Matrix.diagonal d1).charpoly = (Matrix.diagonal d2).charpoly := by
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP1, Matrix.one_mul]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hcp
  have hroots := congrArg Polynomial.roots hcp
  have hroots_prod : ∀ d : Fin 4 → ℂ,
      (∏ k : Fin 4, (Polynomial.X - Polynomial.C (d k))).roots = Finset.univ.val.map d := by
    intro d
    rw [Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero (d k)
  rw [hroots_prod d1, hroots_prod d2] at hroots
  exact hroots

private lemma map_ofReal_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * B).map (fun x : ℝ => (x : ℂ)) =
      A.map (fun x : ℝ => (x : ℂ)) * B.map (fun x : ℝ => (x : ℂ)) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofReal_one :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ)).map (fun x : ℝ => (x : ℂ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-! ### Main theorem -/

theorem solution (G : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hG : G ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    ∃! θ : Fin 3 → ℝ, InChamber θ ∧
      ∃ G1A G1B G2A G2B : Matrix.unitaryGroup Bool ℂ,
        IsCanonicalDecomposition G G1A G1B G2A G2B θ := by
  -- Existence
  obtain ⟨φG, GS, hGS, hG_eq⟩ := exists_specialUnitary_smul_four G hG
  obtain ⟨O1t, hO1t, eps, hsum, hdiag⟩ := exists_real_orthogonal_diagonalization GS hGS
  obtain ⟨O2t, hO2t, _, hfactor⟩ := O2_special_orthogonal GS hGS O1t hO1t eps hsum hdiag
  let θ0 : Fin 3 → ℝ := ![(eps 0 + eps 3) / 2, (eps 1 + eps 3) / 2, (eps 0 + eps 1) / 2]
  have hD_eq : Matrix.diagonal (fun k => Complex.exp ((eps k : ℂ) * Complex.I)) =
      magicQᴴ * nonlocalGate θ0 * magicQ := by
    rw [magic_nonlocalGate_diagonal]
    have hsum4 : eps 0 + eps 1 + eps 2 + eps 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp only [Matrix.diagonal_apply_eq, θ0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] <;>
        congr 1 <;> push_cast
      · ring
      · ring
      · have : (eps 2 : ℂ) = -((eps 0 : ℂ) + eps 1 + eps 3) := by
          have : eps 2 = -(eps 0 + eps 1 + eps 3) := by linarith
          exact_mod_cast this
        rw [this]; ring
      · ring
    · simp [hij]
  obtain ⟨A1, hA1, B1, hB1, hO1_eq⟩ := so4_eq_magic_su2_tensor_su2.2 O1t hO1t
  obtain ⟨A2, hA2, B2, hB2, hO2_eq⟩ := so4_eq_magic_su2_tensor_su2.2 O2t hO2t
  have hGS_decomp : GS = (A2 ⊗ₖ B2) * nonlocalGate θ0 * (A1 ⊗ₖ B1) := by
    apply eq_of_magicQ_conj
    rw [hfactor, hO2_eq, hD_eq, hO1_eq]
    calc magicQᴴ * (A2 ⊗ₖ B2) * magicQ * (magicQᴴ * nonlocalGate θ0 * magicQ) *
          (magicQᴴ * (A1 ⊗ₖ B1) * magicQ)
        = magicQᴴ * (A2 ⊗ₖ B2) * (magicQ * magicQᴴ) * nonlocalGate θ0 *
          (magicQ * magicQᴴ) * (A1 ⊗ₖ B1) * magicQ := by simp only [Matrix.mul_assoc]
      _ = magicQᴴ * ((A2 ⊗ₖ B2) * nonlocalGate θ0 * (A1 ⊗ₖ B1)) * magicQ := by
          simp only [magicQ_mul_conjTranspose, Matrix.mul_one, Matrix.mul_assoc]
  have h0 : HasDecomp G θ0 := by
    refine ⟨⟨A1, hA1.1⟩, ⟨B1, hB1.1⟩, ⟨A2, hA2.1⟩, ⟨B2, hB2.1⟩, φG, ?_⟩
    rw [hG_eq, hGS_decomp]
  obtain ⟨θ, hθ_ch, hθ_dec⟩ := reduce_to_chamber h0
  refine ⟨θ, ⟨hθ_ch, hθ_dec⟩, ?_⟩
  -- Uniqueness
  intro θ' ⟨hθ'_ch, hθ'_dec⟩
  rcases hθ_dec with ⟨G1A, G1B, G2A, G2B, φ, hG1⟩
  rcases hθ'_dec with ⟨G1A', G1B', G2A', G2B', φ', hG2⟩
  -- Express G_{θ'} = e^{iα} (U2A ⊗ U2B) G_θ (U1A ⊗ U1B) with U ∈ U(2)
  let U2A : Matrix.unitaryGroup Bool ℂ := G2A'⁻¹ * G2A
  let U2B : Matrix.unitaryGroup Bool ℂ := G2B'⁻¹ * G2B
  let U1A : Matrix.unitaryGroup Bool ℂ := G1A * G1A'⁻¹
  let U1B : Matrix.unitaryGroup Bool ℂ := G1B * G1B'⁻¹
  have hrelU : nonlocalGate θ' = Complex.exp (((φ - φ' : ℝ) : ℂ) * Complex.I) •
      (((U2A : Matrix Bool Bool ℂ) ⊗ₖ (U2B : Matrix Bool Bool ℂ)) * nonlocalGate θ *
        ((U1A : Matrix Bool Bool ℂ) ⊗ₖ (U1B : Matrix Bool Bool ℂ))) := by
    have heq : Complex.exp ((φ' : ℂ) * Complex.I) •
        (((G2A' : Matrix Bool Bool ℂ) ⊗ₖ (G2B' : Matrix Bool Bool ℂ)) * nonlocalGate θ' *
          ((G1A' : Matrix Bool Bool ℂ) ⊗ₖ (G1B' : Matrix Bool Bool ℂ))) =
        Complex.exp ((φ : ℂ) * Complex.I) •
        (((G2A : Matrix Bool Bool ℂ) ⊗ₖ (G2B : Matrix Bool Bool ℂ)) * nonlocalGate θ *
          ((G1A : Matrix Bool Bool ℂ) ⊗ₖ (G1B : Matrix Bool Bool ℂ))) := by
      rw [← hG2, ← hG1]
    have hmul := congrArg (fun M => Complex.exp (-(φ' : ℂ) * Complex.I) •
        (((G2A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
          ((G2B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) * M *
        (((G1A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
          ((G1B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ))) heq
    have hL : Complex.exp (-(φ' : ℂ) * Complex.I) •
        (((G2A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
          ((G2B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) *
        (Complex.exp ((φ' : ℂ) * Complex.I) •
          (((G2A' : Matrix Bool Bool ℂ) ⊗ₖ (G2B' : Matrix Bool Bool ℂ)) * nonlocalGate θ' *
            ((G1A' : Matrix Bool Bool ℂ) ⊗ₖ (G1B' : Matrix Bool Bool ℂ)))) *
        (((G1A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
          ((G1B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) = nonlocalGate θ' := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
      have h0 : (φ' : ℂ) * Complex.I + -(φ' : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero, one_smul]
      have h2inv : (((G2A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
            ((G2B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) *
          ((G2A' : Matrix Bool Bool ℂ) ⊗ₖ (G2B' : Matrix Bool Bool ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul]
        have hA : ((G2A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) *
            (G2A' : Matrix Bool Bool ℂ) = 1 := by
          simpa using congrArg Subtype.val (inv_mul_cancel G2A')
        have hB : ((G2B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) *
            (G2B' : Matrix Bool Bool ℂ) = 1 := by
          simpa using congrArg Subtype.val (inv_mul_cancel G2B')
        rw [hA, hB, Matrix.one_kronecker_one]
      have h1inv : ((G1A' : Matrix Bool Bool ℂ) ⊗ₖ (G1B' : Matrix Bool Bool ℂ)) *
          (((G1A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
            ((G1B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul]
        have hA : (G1A' : Matrix Bool Bool ℂ) *
            ((G1A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) = 1 := by
          simpa using congrArg Subtype.val (mul_inv_cancel G1A')
        have hB : (G1B' : Matrix Bool Bool ℂ) *
            ((G1B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) = 1 := by
          simpa using congrArg Subtype.val (mul_inv_cancel G1B')
        rw [hA, hB, Matrix.one_kronecker_one]
      calc (((G2A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
              ((G2B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) *
            (((G2A' : Matrix Bool Bool ℂ) ⊗ₖ (G2B' : Matrix Bool Bool ℂ)) * nonlocalGate θ' *
              ((G1A' : Matrix Bool Bool ℂ) ⊗ₖ (G1B' : Matrix Bool Bool ℂ))) *
            (((G1A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
              ((G1B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ))
          = ((((G2A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
              ((G2B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) *
              ((G2A' : Matrix Bool Bool ℂ) ⊗ₖ (G2B' : Matrix Bool Bool ℂ))) * nonlocalGate θ' *
            (((G1A' : Matrix Bool Bool ℂ) ⊗ₖ (G1B' : Matrix Bool Bool ℂ)) *
              (((G1A'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) ⊗ₖ
                ((G1B'⁻¹ : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ))) := by
            simp only [Matrix.mul_assoc]
        _ = nonlocalGate θ' := by rw [h2inv, h1inv, Matrix.one_mul, Matrix.mul_one]
    rw [hL] at hmul
    rw [hmul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
    have hphase : (φ : ℂ) * Complex.I + -(φ' : ℂ) * Complex.I = ((φ - φ' : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hphase]
    congr 1
    simp only [U2A, U2B, U1A, U1B, Submonoid.coe_mul, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
  -- Pull phases out of the four U(2) factors to get SU(2) factors
  obtain ⟨α2A, S2A, hS2A, hU2A⟩ := exists_specialUnitary_smul_two U2A U2A.2
  obtain ⟨α2B, S2B, hS2B, hU2B⟩ := exists_specialUnitary_smul_two U2B U2B.2
  obtain ⟨α1A, S1A, hS1A, hU1A⟩ := exists_specialUnitary_smul_two U1A U1A.2
  obtain ⟨α1B, S1B, hS1B, hU1B⟩ := exists_specialUnitary_smul_two U1B U1B.2
  set β : ℝ := (φ - φ') + α2A + α2B + α1A + α1B
  have hrelS : nonlocalGate θ' = Complex.exp ((β : ℂ) * Complex.I) •
      ((S2A ⊗ₖ S2B) * nonlocalGate θ * (S1A ⊗ₖ S1B)) := by
    rw [hrelU, hU2A, hU2B, hU1A, hU1B]
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Complex.exp_add]
    congr 1
    congr 1
    simp only [β]; push_cast; ring
  -- Take determinants: e^{4 i β} = 1, so s = e^{2 i β} satisfies s = ±1
  set s : ℂ := Complex.exp (2 * (β : ℂ) * Complex.I)
  have hs : s = 1 ∨ s = -1 := by
    have hd := congrArg Matrix.det hrelS
    rw [det_nonlocalGate, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, det_nonlocalGate,
      Matrix.det_kronecker, Matrix.det_kronecker] at hd
    have h2A : S2A.det = 1 := hS2A.2
    have h2B : S2B.det = 1 := hS2B.2
    have h1A : S1A.det = 1 := hS1A.2
    have h1B : S1B.det = 1 := hS1B.2
    rw [h2A, h2B, h1A, h1B] at hd
    simp only [Fintype.card_prod, Fintype.card_bool, one_pow, mul_one] at hd
    have hs2 : s * s = 1 := by
      have : s * s = Complex.exp ((β : ℂ) * Complex.I) ^ (2 * 2) := by
        simp only [s, ← Complex.exp_add, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [this, ← hd]
    have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  -- Conjugate into the magic basis via M3 (part 1) and M4
  obtain ⟨O2, hO2, hO2_eq⟩ := so4_eq_magic_su2_tensor_su2.1 S2A hS2A S2B hS2B
  obtain ⟨O1, hO1, hO1_eq⟩ := so4_eq_magic_su2_tensor_su2.1 S1A hS1A S1B hS1B
  set O1c : Matrix (Fin 4) (Fin 4) ℂ := O1.map (fun x : ℝ => (x : ℂ))
  set O2c : Matrix (Fin 4) (Fin 4) ℂ := O2.map (fun x : ℝ => (x : ℂ))
  have hO1_mul : O1 * O1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hO1.1
  have hO1_tmul : O1ᵀ * O1 = 1 := mul_eq_one_comm.mp hO1_mul
  have hO2_mul : O2 * O2ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hO2.1
  have hO2_tmul : O2ᵀ * O2 = 1 := mul_eq_one_comm.mp hO2_mul
  have hO1c_mul : O1c * O1cᵀ = 1 := by
    have hT : O1ᵀ.map (fun x : ℝ => (x : ℂ)) = O1cᵀ := rfl
    rw [← hT, ← map_ofReal_mul, hO1_mul, map_ofReal_one]
  have hO1c_tmul : O1cᵀ * O1c = 1 := by
    have hT : O1ᵀ.map (fun x : ℝ => (x : ℂ)) = O1cᵀ := rfl
    rw [← hT, ← map_ofReal_mul, hO1_tmul, map_ofReal_one]
  have hO2c_tmul : O2cᵀ * O2c = 1 := by
    have hT : O2ᵀ.map (fun x : ℝ => (x : ℂ)) = O2cᵀ := rfl
    rw [← hT, ← map_ofReal_mul, hO2_tmul, map_ofReal_one]
  set D := magicQᴴ * nonlocalGate θ * magicQ
  set D' := magicQᴴ * nonlocalGate θ' * magicQ
  have hD_rel : D' = Complex.exp ((β : ℂ) * Complex.I) • (O2c * D * O1c) := by
    have hconj := congrArg (fun M => magicQᴴ * M * magicQ) hrelS
    rw [Matrix.mul_smul, Matrix.smul_mul] at hconj
    rw [show D' = magicQᴴ * nonlocalGate θ' * magicQ from rfl, hconj]
    congr 1
    rw [hO2_eq, hO1_eq]
    calc magicQᴴ * ((S2A ⊗ₖ S2B) * nonlocalGate θ * (S1A ⊗ₖ S1B)) * magicQ
        = magicQᴴ * (S2A ⊗ₖ S2B) * (magicQ * magicQᴴ) * nonlocalGate θ *
          (magicQ * magicQᴴ) * (S1A ⊗ₖ S1B) * magicQ := by
            simp only [magicQ_mul_conjTranspose, Matrix.mul_one, Matrix.mul_assoc]
      _ = (magicQᴴ * (S2A ⊗ₖ S2B) * magicQ) * D * (magicQᴴ * (S1A ⊗ₖ S1B) * magicQ) := by
            simp only [D, Matrix.mul_assoc]
  have hD_sq : ∀ ψ : Fin 3 → ℝ,
      (magicQᴴ * nonlocalGate ψ * magicQ)ᵀ * (magicQᴴ * nonlocalGate ψ * magicQ) =
        Matrix.diagonal (eigZ ψ) := by
    intro ψ
    rw [magic_nonlocalGate_diagonal, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;>
        (rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq];
         dsimp [eigZ]; rw [← Complex.exp_add]; congr 1; ring)
    · simp [hij]
  have hsim : Matrix.diagonal (eigZ θ') = O1cᵀ * Matrix.diagonal (fun k => s * eigZ θ k) * O1c := by
    have h1 : D'ᵀ * D' = s • (O1cᵀ * (Dᵀ * D) * O1c) := by
      rw [hD_rel, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hss : Complex.exp ((β : ℂ) * Complex.I) * Complex.exp ((β : ℂ) * Complex.I) = s := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hss]
      congr 1
      calc (O2c * D * O1c)ᵀ * (O2c * D * O1c)
          = O1cᵀ * Dᵀ * (O2cᵀ * O2c) * D * O1c := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = O1cᵀ * (Dᵀ * D) * O1c := by rw [hO2c_tmul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hD_sq θ', hD_sq θ] at h1
    rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hm := multiset_eq_of_diagonal_similar (eigZ θ') (fun k => s * eigZ θ k) O1c
    hO1c_mul hO1c_tmul hsim
  exact chamber_unique_of_multiset hθ_ch hθ'_ch s hs hm
