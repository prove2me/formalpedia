-- Prove2me | solution 1 for NoLowDegTest.lemma_3_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:13:31.994301+00:00
-- url     : https://prove2.me/submissions/e0889975-fd9c-49cc-9593-4b58114ccca0

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2
import Theorems.hex_bd.hex_03.Thm_NoLowDegTest_lemma_3_19
import Theorems.hex_97.hex_27.Thm_NoLowDegTest_fact_3_20
import Theorems.hex_30.hex_32.Thm_NoLowDegTest_fact_3_21

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder

open NoLowDegTest

namespace TNTool

open Polynomial

/-- Sum of the absolute real parts of the roots of a complex polynomial. -/
noncomputable def tnr (p : ℂ[X]) : ℝ := (p.roots.map (fun z => |z.re|)).sum

lemma tnr_mul {p r : ℂ[X]} (hp : p ≠ 0) (hr : r ≠ 0) : tnr (p * r) = tnr p + tnr r := by
  unfold tnr
  rw [Polynomial.roots_mul (mul_ne_zero hp hr), Multiset.map_add, Multiset.sum_add]

lemma tnr_X_pow (n : ℕ) : tnr ((X : ℂ[X]) ^ n) = 0 := by
  unfold tnr
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton, Complex.zero_re, abs_zero, smul_zero]

lemma traceNorm_eq_sum_abs {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold traceNorm
  have hB := isHermitian_conjTranspose_mul_self A
  have h1 : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [cfc_pow_id A 2 hA.isSelfAdjoint, sq, hA.eq]
  have h2 : (Aᴴ * A).charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [h1, hA.charpoly_cfc_eq, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      rw [Multiset.bind_singleton]
      rfl
    · rw [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hB.roots_charpoly_eq_eigenvalues] at h2
  have h4 := congrArg (fun s => (s.map (fun z : ℂ => Real.sqrt (RCLike.re z))).sum) h2
  simp only [Multiset.map_map, Function.comp_def, RCLike.re_to_complex,
    Complex.ofReal_re] at h4
  simp only [Finset.sum_eq_multiset_sum]
  refine h4.trans ?_
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  exact Real.sqrt_sq_eq_abs _

lemma traceNorm_eq_tnr {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = tnr A.charpoly := by
  rw [traceNorm_eq_sum_abs A hA, tnr, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

lemma traceNorm_reindex {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (A : Matrix κ κ ℂ) (hA : A.IsHermitian) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hA' : (Matrix.reindex e e A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA, Matrix.charpoly_reindex]

/-- Trace norm of a block-diagonal Hermitian matrix with respect to a predicate. -/
lemma traceNorm_two_block {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ)
    (hA : A.IsHermitian) (P : X → Prop) [DecidablePred P]
    (hblk : ∀ x y, P x → ¬ P y → A x y = 0) :
    traceNorm A = traceNorm (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) +
      traceNorm (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
  set e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have h1 : traceNorm A = traceNorm (Matrix.reindex e.symm e.symm A) :=
    (traceNorm_reindex e.symm A hA).symm
  have hblk2 : ∀ x y, ¬ P x → P y → A x y = 0 := by
    intro x y hx hy
    have := hblk y x hy hx
    have h := congrFun (congrFun hA.eq x) y
    rw [Matrix.conjTranspose_apply, this, star_zero] at h
    exact h.symm
  have h2 : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks
      (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) 0
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) (Subtype.val : {x // P x} → X))
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp [e, Matrix.reindex_apply]
    · simp only [e, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact hblk _ _ a.2 b.2
    · simp [e, Matrix.reindex_apply]
    · simp [e, Matrix.reindex_apply]
  have hA1 : (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val).IsHermitian := hA.submatrix _
  have hA2 : (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val).IsHermitian :=
    hA.submatrix _
  have hA' : (Matrix.reindex e.symm e.symm A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [h1, traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA1, traceNorm_eq_tnr _ hA2, h2,
    Matrix.charpoly_fromBlocks_zero₁₂]
  exact tnr_mul (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero

/-- Isometric conjugation preserves the trace norm of a Hermitian matrix. -/
lemma traceNorm_conj_isometry {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (W : Matrix Y X ℂ) (hW : Wᴴ * W = 1) (B : Matrix X X ℂ)
    (hB : B.IsHermitian) : traceNorm (W * B * Wᴴ) = traceNorm B := by
  have hH : (W * B * Wᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  rw [traceNorm_eq_tnr _ hH, traceNorm_eq_tnr _ hB]
  have h := Matrix.charpoly_mul_comm' W (B * Wᴴ)
  rw [Matrix.mul_assoc B, hW, Matrix.mul_one, ← Matrix.mul_assoc] at h
  have h' := congrArg tnr h
  rw [tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_X_pow, tnr_X_pow] at h'
  linarith

/-- The inclusion isometry of a subtype. -/
def incl {X : Type*} [DecidableEq X] (P : X → Prop) : Matrix X {x // P x} ℂ :=
  fun x y => if x = y.1 then 1 else 0

lemma incl_isometry {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P] :
    (incl P)ᴴ * incl P = 1 := by
  ext a b
  simp only [incl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a = b
    · subst h; simp
    · have : ¬ a.1 = b.1 := fun h' => h (Subtype.ext h')
      simp [this, h]
  · intro x _ hx
    have : ¬ x = a.1 := hx
    simp [this]
  · simp

lemma incl_mul_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (M : Matrix {x // P x} Z ℂ) (x : X) (b : Z) :
    (incl P * M) x b = if hx : P x then M ⟨x, hx⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : P x
  · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ x = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hx]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ x = c.1 := fun h' => hx (h' ▸ c.2)
    simp [incl, this]

lemma mul_incl_conj_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop)
    [DecidablePred P] (N : Matrix Z {x // P x} ℂ) (a : Z) (y : X) :
    (N * (incl P)ᴴ) a y = if hy : P y then N a ⟨y, hy⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : P y
  · rw [dif_pos hy, Finset.sum_eq_single ⟨y, hy⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ y = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ y = c.1 := fun h' => hy (h' ▸ c.2)
    simp [incl, this]

/-- Compressing by a diagonal projection: trace norm of the compression equals that of the
submatrix. -/
lemma traceNorm_compress {X : Type*} [Fintype X] [DecidableEq X] (D : Matrix X X ℂ)
    (hD : D.IsHermitian) (P : X → Prop) [DecidablePred P] :
    traceNorm (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) * D *
        Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0)) =
      traceNorm (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) := by
  have key := traceNorm_conj_isometry (incl P) (incl_isometry P)
    (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) (hD.submatrix _)
  rw [← key]
  congr 1
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_incl_conj_apply]
  by_cases hy : P y
  · rw [dif_pos hy, incl_mul_apply]
    by_cases hx : P x
    · simp [hx, hy]
    · simp [hx]
  · simp [hy]

lemma proj_herm {κ : Type*} [Fintype κ] (v : κ → ℂ) : (proj v)ᴴ = proj v := by
  unfold proj
  rw [Matrix.conjTranspose_vecMulVec, star_star]

end TNTool

namespace L322

open TNTool

lemma rho0_herm (m q t : ℕ) [Fact q.Prime] : (rho0 m q t).IsHermitian := by
  unfold Matrix.IsHermitian rho0
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, proj_herm]
  congr 1
  simp

lemma rho1_herm (m q t : ℕ) [Fact q.Prime] : (rho1 m q t).IsHermitian := by
  unfold Matrix.IsHermitian rho1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, proj_herm]
  congr 1
  simp

lemma blk (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (X Y : Fin t → (Fin m → ZMod q))
    (hX : (colMat X).rank = t) (hY : ¬ (colMat Y).rank = t) :
    (rho0 m q t - rho1 m q t) X Y = 0 := by
  have h0 : rho0 m q t X Y = 0 := by
    rw [NoLowDegTest.lemma_3_19]
    rw [if_neg, mul_zero]
    rintro ⟨h1, -⟩
    exact hY (NoLowDegTest.fact_3_21 (colMat X) (colMat Y) hX h1).1
  have h1 : rho1 m q t X Y = 0 := by
    rw [(NoLowDegTest.fact_3_20 m q t hm).2 X Y, h0, mul_zero]
  rw [Matrix.sub_apply, h0, h1, sub_zero]

end L322

open TNTool L322 in
theorem solution (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (rho0 m q t - rho1 m q t) =
      traceNorm (PiEq m q t * (rho0 m q t - rho1 m q t) * PiEq m q t) +
        traceNorm (PiLt m q t * (rho0 m q t - rho1 m q t) * PiLt m q t) := by
  have hD : (rho0 m q t - rho1 m q t).IsHermitian := (rho0_herm m q t).sub (rho1_herm m q t)
  have hEq : PiEq m q t = Matrix.diagonal
      (fun X : Fin t → (Fin m → ZMod q) => if (colMat X).rank = t then (1 : ℂ) else 0) := rfl
  have hLt : PiLt m q t = Matrix.diagonal
      (fun X : Fin t → (Fin m → ZMod q) => if ¬ (colMat X).rank = t then (1 : ℂ) else 0) := by
    unfold PiLt
    rw [hEq, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext X
    by_cases h : (colMat X).rank = t <;> simp [h]
  rw [hEq, hLt, traceNorm_compress _ hD, traceNorm_compress _ hD]
  exact traceNorm_two_block _ hD (fun X => (colMat X).rank = t)
    (fun X Y hX hY => blk m q t hm X Y hX hY)
