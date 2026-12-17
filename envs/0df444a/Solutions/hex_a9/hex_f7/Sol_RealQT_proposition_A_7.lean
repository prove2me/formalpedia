-- Prove2me | solution 1 for RealQT.proposition_A_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:34:45.701835+00:00
-- url     : https://prove2.me/submissions/930c3b56-8f81-4661-9d8c-d08fa2f15f97

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Theorems.hex_7b.hex_cd.Thm_RealQT_proposition_B_3
import Theorems.hex_13.hex_b1.Thm_RealQT_corollary_B_6

open scoped Kronecker Matrix ComplexOrder

open RealQT

/-! ### Kronecker-product helpers -/

private lemma neg_kron {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private lemma kron_neg {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j
  simp [Matrix.kroneckerMap_apply]

private lemma kron_sub {α β γ δ : Type*} (A : Matrix α β ℝ) (B C : Matrix γ δ ℝ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j
  simp [Matrix.kroneckerMap_apply, mul_sub]

private lemma sub_kron {α β γ δ : Type*} (A B : Matrix α β ℝ) (C : Matrix γ δ ℝ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext i j
  simp [Matrix.kroneckerMap_apply, sub_mul]

private lemma trace_reindex_self {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp e.symm (fun i => M i i)

/-! ### Symmetry and traces of `Ī⁽ⁿ⁾`, `J̄⁽ⁿ⁾` -/

private lemma J2_diag (b : Fin 2) : J2 b b = 0 := by
  fin_cases b <;> simp [J2]

private lemma base_props :
    (Ibar 1)ᵀ = Ibar 1 ∧ (Jbar 1)ᵀ = -Jbar 1 ∧ (Ibar 1).trace = 2 ∧ (Jbar 1).trace = 0 := by
  have hI : Ibar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => I2 (x 0) (y 0) := rfl
  have hJ : Jbar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => J2 (x 0) (y 0) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x y
    simp only [hI, Matrix.transpose_apply, Matrix.of_apply, I2, Matrix.one_apply, eq_comm]
  · ext x y
    simp only [hJ, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    generalize x 0 = a
    generalize y 0 = b
    fin_cases a <;> fin_cases b <;> simp [J2]
  · simp only [hI, Matrix.trace, Matrix.diag, Matrix.of_apply, I2, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  · simp only [hJ, Matrix.trace, Matrix.diag, Matrix.of_apply, J2_diag, Finset.sum_const_zero]

private lemma ibar_props (n : ℕ) (hn : 1 ≤ n) :
    (Ibar n)ᵀ = Ibar n ∧ (Jbar n)ᵀ = -Jbar n ∧ (Ibar n).trace = 2 ∧ (Jbar n).trace = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact base_props
  | succ n hn ih =>
    obtain ⟨hIT, hJT, hItr, hJtr⟩ := ih
    obtain ⟨hIT1, hJT1, hItr1, hJtr1⟩ := base_props
    obtain ⟨hI, hJ⟩ := corollary_B_6 n 1 hn le_rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hI, Matrix.transpose_reindex, Matrix.transpose_smul, Matrix.transpose_sub,
        ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, hIT, hJT, hIT1, hJT1,
        neg_kron, kron_neg, neg_neg]
    · rw [hJ, Matrix.transpose_reindex, Matrix.transpose_smul, Matrix.transpose_add,
        ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, hIT, hJT, hIT1, hJT1,
        neg_kron, kron_neg, ← neg_add, smul_neg]
      ext i j
      simp [Matrix.reindex_apply]
    · rw [hI, trace_reindex_self, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_kronecker,
        Matrix.trace_kronecker, hItr, hJtr, hItr1, hJtr1, smul_eq_mul]
      norm_num
    · rw [hJ, trace_reindex_self, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_kronecker,
        Matrix.trace_kronecker, hItr, hJtr, hItr1, hJtr1, smul_eq_mul]
      norm_num

/-! ### The n-fold mapping on rectangular matrices -/

/-- `Γ̄⁽ⁿ⁾` extended to rectangular complex matrices. -/
private noncomputable def G (n : ℕ) {α β : Type*} (B : Matrix α β ℂ) :
    Matrix ((Fin n → Fin 2) × α) ((Fin n → Fin 2) × β) ℝ :=
  Ibar n ⊗ₖ B.map Complex.re + Jbar n ⊗ₖ B.map Complex.im

private lemma map_re_mul {α β γ : Type*} [Fintype β] (B : Matrix α β ℂ) (C : Matrix β γ ℂ) :
    (B * C).map Complex.re = B.map Complex.re * C.map Complex.re - B.map Complex.im * C.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]

private lemma map_im_mul {α β γ : Type*} [Fintype β] (B : Matrix α β ℂ) (C : Matrix β γ ℂ) :
    (B * C).map Complex.im = B.map Complex.re * C.map Complex.im + B.map Complex.im * C.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]

private lemma G_mul (n : ℕ) (hn : 1 ≤ n) {α β γ : Type*} [Fintype β]
    (B : Matrix α β ℂ) (C : Matrix β γ ℂ) : G n (B * C) = G n B * G n C := by
  obtain ⟨⟨hI2, hJ2, hJI, hIJ⟩, -⟩ := proposition_B_3 n hn
  have hJJ : Jbar n * Jbar n = -Ibar n := by rw [hJ2, neg_neg]
  unfold G
  rw [map_re_mul, map_im_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← hI2, ← hIJ, ← hJI, hJJ, kron_sub, Matrix.kronecker_add, neg_kron]
  abel

private lemma G_conjTranspose (n : ℕ) (hn : 1 ≤ n) {α β : Type*} (B : Matrix α β ℂ) :
    G n Bᴴ = (G n B)ᵀ := by
  obtain ⟨hIT, hJT, -, -⟩ := ibar_props n hn
  have hIs : ∀ x y, Ibar n y x = Ibar n x y := fun x y => by
    rw [← Matrix.transpose_apply (Ibar n) x y, hIT]
  have hJs : ∀ x y, Jbar n y x = -Jbar n x y := fun x y => by
    rw [← Matrix.transpose_apply (Jbar n) x y, hJT, Matrix.neg_apply]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [G, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, hIs x y, hJs x y]
  ring

private lemma trace_G (n : ℕ) (hn : 1 ≤ n) {α : Type*} [Fintype α] (B : Matrix α α ℂ) :
    (G n B).trace = 2 * (B.map Complex.re).trace := by
  obtain ⟨-, -, hItr, hJtr⟩ := ibar_props n hn
  unfold G
  rw [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, hItr, hJtr]
  ring

private lemma nGamma_eq_G (n : ℕ) {ι : Type*} (A : Matrix ι ι ℂ) : nGamma n A = G n A := rfl

theorem solution (n : ℕ) (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∀ (A B : Matrix ι ι ℂ) (a b : ℝ),
      nGamma n (a • A + b • B) = a • nGamma n A + b • nGamma n B) ∧
    (∀ A B : Matrix ι ι ℂ, nGamma n (A * B) = nGamma n A * nGamma n B) ∧
    (∀ A : Matrix ι ι ℂ, nGamma n Aᴴ = (nGamma n A)ᵀ) ∧
    (∀ A : Matrix ι ι ℂ, A.PosSemidef → (nGamma n A).PosSemidef) ∧
    nGamma n (1 : Matrix ι ι ℂ) = Ibar n ⊗ₖ (1 : Matrix ι ι ℝ) ∧
    (∀ A : Matrix ι ι ℂ, A.IsHermitian → A.trace = (((nGamma n A).trace / 2 : ℝ) : ℂ)) ∧
    (∀ A B : Matrix ι ι ℂ, A.IsHermitian → B.IsHermitian →
      (Aᴴ * B).trace = ((((nGamma n A)ᵀ * nGamma n B).trace / 2 : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (24a) real-linearity
    intro A B a b
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [nGamma, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.map_apply, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  · -- (24b) multiplicativity
    intro A B
    simp only [nGamma_eq_G]
    exact G_mul n hn A B
  · -- (24c) adjoints go to transposes
    intro A
    simp only [nGamma_eq_G]
    exact G_conjTranspose n hn A
  · -- (25a) positivity: `A = Bᴴ B` gives `Γ̄⁽ⁿ⁾{A} = Γ̄⁽ⁿ⁾{B}ᵀ Γ̄⁽ⁿ⁾{B}`
    intro A hA
    obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
    let B : Matrix (Fin m) ι ℂ := Matrix.of fun i j => star (v i j)
    have hAB : A = Bᴴ * B := by
      rw [hv]
      ext j k
      simp [B, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply]
    rw [nGamma_eq_G, hAB, G_mul n hn, G_conjTranspose n hn,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · -- (25b) the identity goes to `Ī⁽ⁿ⁾ ⊗ 1`
    ext ⟨x, i⟩ ⟨y, j⟩
    simp only [nGamma, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  · -- (25c) traces of Hermitian matrices
    intro A hA
    rw [nGamma_eq_G, trace_G n hn]
    apply Complex.ext
    · simp [Matrix.trace, Complex.re_sum]
    · simp only [Matrix.trace, Matrix.diag, Complex.im_sum, Complex.ofReal_im]
      apply Finset.sum_eq_zero
      intro i _
      have h := congrFun (congrFun hA i) i
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      exact Complex.conj_eq_iff_im.mp h
  · -- (25d) the Hilbert–Schmidt pairing of Hermitian matrices
    intro A B hA hB
    rw [nGamma_eq_G, nGamma_eq_G, ← G_conjTranspose n hn, ← G_mul n hn, trace_G n hn]
    -- `tr(A†B)` is real for Hermitian `A`, `B`
    have hreal : (Aᴴ * B).trace.im = 0 := by
      have h1 : star ((Aᴴ * B).trace) = (Aᴴ * B).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hA.eq, hB.eq, Matrix.trace_mul_comm]
      exact Complex.conj_eq_iff_im.mp h1
    apply Complex.ext
    · simp [Matrix.trace, Complex.re_sum]
    · rw [hreal, Complex.ofReal_im]
