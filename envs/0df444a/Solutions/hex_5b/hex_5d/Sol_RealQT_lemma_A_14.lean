-- Prove2me | solution 1 for RealQT.lemma_A_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:45:01.398448+00:00
-- url     : https://prove2.me/submissions/e0b6d8a9-0918-4dbc-8e8b-17dd6fcb52d7

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_60.hex_39.Def_RealQT_rprod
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

private lemma kron_one_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (A ⊗ₖ (1 : Matrix β β ℝ)) * (B ⊗ₖ C) = (A * B) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma mul_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A B : Matrix α α ℝ) (C : Matrix β β ℝ) :
    (B ⊗ₖ C) * (A ⊗ₖ (1 : Matrix β β ℝ)) = (B * A) ⊗ₖ C := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma trace_reindex_self {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℝ) : (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact Equiv.sum_comp e.symm (fun i => M i i)

/-- Trace of a matrix against a symmetric one vanishes when the first is antisymmetric. -/
private lemma trace_antisymm_mul_symm {α : Type*} [Fintype α] (N L : Matrix α α ℝ)
    (hN : Nᵀ = -N) (hL : Lᵀ = L) : (N * L).trace = 0 := by
  have h : (N * L).trace = -(N * L).trace := by
    calc (N * L).trace = ((N * L)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Lᵀ * Nᵀ).trace := by rw [Matrix.transpose_mul]
      _ = (L * -N).trace := by rw [hN, hL]
      _ = -(N * L).trace := by rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

/-! ### The phase-left Kronecker product -/

section kronPL

variable {j k : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]

private lemma kronPL_mul (X X' : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (Y Y' : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    kronPL X Y * kronPL X' Y' = kronPL (X * X') (Y * Y') := by
  unfold kronPL
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

private lemma trace_kronPL (X : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (Y : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    (kronPL X Y).trace = X.trace * Y.trace := by
  unfold kronPL
  rw [trace_reindex_self, Matrix.trace_kronecker]

private lemma kronPL_neg_neg (X : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (Y : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    kronPL (-X) (-Y) = kronPL X Y := by
  ext p q
  simp [kronPL, Matrix.kroneckerMap_apply]

end kronPL

/-! ### Symmetry of `Ī⁽ⁿ⁾`, `J̄⁽ⁿ⁾` -/

private lemma base_props : (Ibar 1)ᵀ = Ibar 1 ∧ (Jbar 1)ᵀ = -Jbar 1 := by
  have hI : Ibar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => I2 (x 0) (y 0) := rfl
  have hJ : Jbar 1 = Matrix.of fun x y : Fin 1 → Fin 2 => J2 (x 0) (y 0) := rfl
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [hI, Matrix.transpose_apply, Matrix.of_apply, I2, Matrix.one_apply, eq_comm]
  · ext x y
    simp only [hJ, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    generalize x 0 = a
    generalize y 0 = b
    fin_cases a <;> fin_cases b <;> simp [J2]

private lemma ibar_props (n : ℕ) (hn : 1 ≤ n) : (Ibar n)ᵀ = Ibar n ∧ (Jbar n)ᵀ = -Jbar n := by
  induction n, hn using Nat.le_induction with
  | base => exact base_props
  | succ n hn ih =>
    obtain ⟨hIT, hJT⟩ := ih
    obtain ⟨hIT1, hJT1⟩ := base_props
    obtain ⟨hI, hJ⟩ := corollary_B_6 n 1 hn le_rfl
    refine ⟨?_, ?_⟩
    · rw [hI, Matrix.transpose_reindex, Matrix.transpose_smul, Matrix.transpose_sub,
        ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, hIT, hJT, hIT1, hJT1,
        neg_kron, kron_neg, neg_neg]
    · rw [hJ, Matrix.transpose_reindex, Matrix.transpose_smul, Matrix.transpose_add,
        ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, hIT, hJT, hIT1, hJT1,
        neg_kron, kron_neg, ← neg_add, smul_neg]
      ext i j
      simp [Matrix.reindex_apply]

/-! ### Images of Hermitian matrices -/

private lemma nGamma_transpose (n : ℕ) (hn : 1 ≤ n) {ι : Type*} (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) : (nGamma n A)ᵀ = nGamma n A := by
  obtain ⟨hIT, hJT⟩ := ibar_props n hn
  have hIs : ∀ x y, Ibar n y x = Ibar n x y := fun x y => by
    rw [← Matrix.transpose_apply (Ibar n) x y, hIT]
  have hJs : ∀ x y, Jbar n y x = -Jbar n x y := fun x y => by
    rw [← Matrix.transpose_apply (Jbar n) x y, hJT, Matrix.neg_apply]
  have hAs : ∀ a b, A b a = star (A a b) := fun a b => by
    rw [← Matrix.conjTranspose_apply, hA.eq]
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [nGamma, Matrix.transpose_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, hIs y x, hJs y x, hAs a b, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma absorb_I (n : ℕ) (hn : 1 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A = nGamma n A ∧
      nGamma n A * (Ibar n ⊗ₖ (1 : Matrix ι ι ℝ)) = nGamma n A ∧
      (Jbar n ⊗ₖ (1 : Matrix ι ι ℝ)) * nGamma n A = nGamma n A * (Jbar n ⊗ₖ (1 : Matrix ι ι ℝ)) := by
  obtain ⟨⟨hI2, -, hJI, hIJ⟩, -⟩ := proposition_B_3 n hn
  unfold nGamma
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_add, kron_one_mul, kron_one_mul, ← hI2, ← hIJ]
  · rw [Matrix.add_mul, mul_kron_one, mul_kron_one, ← hI2, ← hJI]
  · rw [Matrix.mul_add, Matrix.add_mul, kron_one_mul, kron_one_mul, mul_kron_one, mul_kron_one,
      ← hJI, ← hIJ]

theorem solution (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] :
    (∀ (A L : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
        (B R : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ),
      (rprod A B * kronPL L R).trace = (rprod A B * rprod L R).trace) ∧
    (∀ (A L : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
        (B R : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ),
      Aᵀ = A → (Jbar j ⊗ₖ (1 : Matrix ιA ιA ℝ)) * A = A * (Jbar j ⊗ₖ (1 : Matrix ιA ιA ℝ)) →
      Bᵀ = B → (Jbar k ⊗ₖ (1 : Matrix ιB ιB ℝ)) * B = B * (Jbar k ⊗ₖ (1 : Matrix ιB ιB ℝ)) →
        (rprod A B * kronPL L R).trace = (rprod (A * L) (B * R)).trace) ∧
    ∀ (A₀ : Matrix ιA ιA ℂ) (B₀ : Matrix ιB ιB ℂ), A₀.IsHermitian → B₀.IsHermitian →
      ∀ (L : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
        (R : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ),
        Lᵀ = L → Rᵀ = R →
          (rprod (nGamma j A₀) (nGamma k B₀) * kronPL L R).trace =
              (1 / 2 : ℝ) * (nGamma j A₀ * L).trace * (nGamma k B₀ * R).trace ∧
          (rprod (nGamma j A₀) (nGamma k B₀) * kronPL L R).trace =
              (1 / 2 : ℝ) * (kronPL (nGamma j A₀) (nGamma k B₀) * kronPL L R).trace := by
  obtain ⟨⟨hIj2, hJj2, hJIj, hIJj⟩, -⟩ := proposition_B_3 j hj
  obtain ⟨⟨hIk2, hJk2, hJIk, hIJk⟩, -⟩ := proposition_B_3 k hk
  obtain ⟨⟨hIn2, -, -, -⟩, -⟩ := proposition_B_3 (j + k) (by omega)
  obtain ⟨hIbar, -⟩ := corollary_B_6 j k hj hk
  -- notation
  set Ij : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ := Ibar j ⊗ₖ (1 : Matrix ιA ιA ℝ)
    with hIjdef
  set Jj : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ := Jbar j ⊗ₖ (1 : Matrix ιA ιA ℝ)
    with hJjdef
  set Ik : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ := Ibar k ⊗ₖ (1 : Matrix ιB ιB ℝ)
    with hIkdef
  set Jk : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ := Jbar k ⊗ₖ (1 : Matrix ιB ιB ℝ)
    with hJkdef
  set II : Matrix ((Fin (j + k) → Fin 2) × (ιA × ιB)) ((Fin (j + k) → Fin 2) × (ιA × ιB)) ℝ :=
    Ibar (j + k) ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℝ) with hIIdef
  have hJJj0 : Jbar j * Jbar j = -Ibar j := by rw [hJj2, neg_neg]
  have hJJk0 : Jbar k * Jbar k = -Ibar k := by rw [hJk2, neg_neg]
  have hJJj : Jj * Jj = -Ij := by
    rw [hJjdef, hIjdef, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJJj0, neg_kron]
  have hJJk : Jk * Jk = -Ik := by
    rw [hJkdef, hIkdef, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hJJk0, neg_kron]
  -- `Ī⁽ʲ⁺ᵏ⁾ ⊗ 1` is idempotent and splits as `½(P − Q)`
  have hII : II * II = II := by
    rw [hIIdef, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hIn2]
  have hII' : ∀ Z, II * (II * Z) = II * Z := fun Z => by rw [← Matrix.mul_assoc, hII]
  have hsplit : II = (1 / 2 : ℝ) • (kronPL Ij Ik - kronPL Jj Jk) := by
    rw [hIIdef, hIbar]
    ext ⟨p, a, b⟩ ⟨q, a', b'⟩
    simp only [hIjdef, hJjdef, hIkdef, hJkdef, kronPL, plEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.coe_refl, id, Prod.map, Equiv.prodProdProdComm_symm,
      Equiv.prodProdProdComm_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  refine ⟨?_, ?_, ?_⟩
  · -- (43)
    intro A L B R
    unfold rprod
    rw [← hIIdef]
    have e1 : II * kronPL A B * II * (II * kronPL L R * II) =
        (II * kronPL A B * II * kronPL L R) * II := by
      simp only [Matrix.mul_assoc, hII']
    rw [e1, Matrix.trace_mul_comm (II * kronPL A B * II * kronPL L R) II]
    simp only [← Matrix.mul_assoc, hII]
  · -- (44)
    intro A L B R _ hJA _ hJB
    have hIA : Ij * A = A * Ij := by
      have : Ij = -(Jj * Jj) := by rw [hJJj, neg_neg]
      rw [this, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hJA, ← Matrix.mul_assoc, hJA,
        Matrix.mul_assoc]
    have hIB : Ik * B = B * Ik := by
      have : Ik = -(Jk * Jk) := by rw [hJJk, neg_neg]
      rw [this, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hJB, ← Matrix.mul_assoc, hJB,
        Matrix.mul_assoc]
    have hcomm : II * kronPL A B = kronPL A B * II := by
      rw [hsplit, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, kronPL_mul,
        kronPL_mul, kronPL_mul, kronPL_mul, hIA, hIB, hJA, hJB]
    unfold rprod
    rw [← hIIdef, ← kronPL_mul]
    -- both sides equal `tr(X II Y)`
    have lhs : II * kronPL A B * II * kronPL L R = kronPL A B * II * kronPL L R := by
      rw [hcomm, Matrix.mul_assoc (kronPL A B) II II, hII]
    have rhs : (II * (kronPL A B * kronPL L R) * II).trace =
        (kronPL A B * II * kronPL L R).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hII, ← Matrix.mul_assoc, hcomm]
    rw [lhs, rhs]
  · -- (45)–(46)
    intro A₀ B₀ hA₀ hB₀ L R hL hR
    obtain ⟨hPA, hAP, hQA⟩ := absorb_I j hj A₀
    obtain ⟨hPB, hBP, hQB⟩ := absorb_I k hk B₀
    have hAT := nGamma_transpose j hj A₀ hA₀
    obtain ⟨-, hJjT⟩ := ibar_props j hj
    set A := nGamma j A₀ with hAdef
    set B := nGamma k B₀ with hBdef
    set X := kronPL A B with hXdef
    set P := kronPL Ij Ik with hPdef
    set Q := kronPL Jj Jk with hQdef
    have hPX : P * X = X := by rw [hPdef, hXdef, kronPL_mul, hPA, hPB]
    have hXP : X * P = X := by rw [hPdef, hXdef, kronPL_mul, hAP, hBP]
    have hQX : Q * X = X * Q := by rw [hQdef, hXdef, kronPL_mul, kronPL_mul, hQA, hQB]
    have hQQ : Q * Q = P := by rw [hQdef, kronPL_mul, hJJj, hJJk, kronPL_neg_neg]
    -- the sandwich `II X II = ½ (X − X Q)`
    have hsand : II * X * II = (1 / 2 : ℝ) • (X - X * Q) := by
      rw [hsplit, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.sub_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPX, hXP, hQX, Matrix.mul_assoc X Q P,
        Matrix.mul_assoc X Q Q, hQQ, hXP]
      have hQP : Q * P = Q := by
        rw [hQdef, hPdef, kronPL_mul]
        congr 1
        · rw [hJjdef, hIjdef, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hJIj]
        · rw [hJkdef, hIkdef, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hJIk]
      rw [hQP]
      module
    -- `tr(X Q Y) = 0`
    have hJjT' : Jjᵀ = -Jj := by
      rw [hJjdef, ← Matrix.kroneckerMap_transpose, hJjT, Matrix.transpose_one, neg_kron]
    have hN : (A * Jj)ᵀ = -(A * Jj) := by
      rw [Matrix.transpose_mul, hJjT', hAT, Matrix.neg_mul, ← hQA]
    have hXQY : (X * Q * kronPL L R).trace = 0 := by
      rw [hXdef, hQdef, kronPL_mul, kronPL_mul, trace_kronPL,
        trace_antisymm_mul_symm (A * Jj) L hN hL, zero_mul]
    have h46 : (rprod A B * kronPL L R).trace = (1 / 2 : ℝ) * (X * kronPL L R).trace := by
      unfold rprod
      rw [← hIIdef, ← hXdef, hsand, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul,
        Matrix.trace_sub, hXQY, sub_zero, smul_eq_mul]
    refine ⟨?_, h46⟩
    rw [h46, hXdef, kronPL_mul, trace_kronPL]
    ring
