-- Prove2me | solution 1 for QMAQCMASpecForr.corollary_13_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:50:15.268694+00:00
-- url     : https://prove2.me/submissions/97a94655-cd92-4378-919c-863fd3fb6544
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13
import Theorems.hex_28.hex_e1.Thm_QMAQCMASpecForr_lemma_13_10

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator Kronecker
open Matrix Classical

namespace Cor1311Proof

lemma opNorm_eq {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (A : Matrix m k ℂ) :
    QMAQCMASpecForr.opNorm A = ‖A‖ := rfl

/-- The permutation matrix of an equivalence. -/
def permM {α β : Type} [DecidableEq α] (e : α ≃ β) : Matrix β α ℂ :=
  fun b a => if a = e.symm b then 1 else 0

lemma permM_mul_apply {α β γ : Type} [Fintype α] [DecidableEq α] (e : α ≃ β)
    (N : Matrix α γ ℂ) (b : β) (x : γ) : (permM e * N) b x = N (e.symm b) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b)]
  · simp [permM]
  · intro a _ ha
    simp [permM, ha]
  · simp

lemma mul_permM_conj_apply {α β γ : Type} [Fintype α] [DecidableEq α] (e : α ≃ β)
    (N : Matrix γ α ℂ) (x : γ) (b : β) : (N * (permM e)ᴴ) x b = N x (e.symm b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b)]
  · simp [permM]
  · intro a _ ha
    simp [permM, ha]
  · simp

lemma permM_conj_mul {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : (permM e)ᴴ * permM e = 1 := by
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e a)]
  · simp only [Matrix.conjTranspose_apply, permM, Equiv.symm_apply_apply, if_true, star_one,
      one_mul]
    by_cases h : a = a'
    · subst h
      simp
    · have : a' ≠ a := fun h' => h h'.symm
      simp [this, h]
  · intro b _ hb
    have : a ≠ e.symm b := by
      intro h
      apply hb
      rw [h, Equiv.apply_symm_apply]
    simp [Matrix.conjTranspose_apply, permM, this]
  · simp

lemma permM_mul_conj {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : permM e * (permM e)ᴴ = 1 := by
  ext b b'
  rw [permM_mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  simp only [permM]
  by_cases h : b = b'
  · subst h
    simp
  · have : e.symm b ≠ e.symm b' := fun h' => h (e.symm.injective h')
    simp [this, h]

lemma norm_one_le (γ : Type) [Fintype γ] [DecidableEq γ] : ‖(1 : Matrix γ γ ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simp

/-- The operator norm is invariant under a simultaneous reindexing of rows and columns. -/
lemma norm_submatrix_equiv {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix α α ℂ) : ‖M.submatrix e.symm e.symm‖ = ‖M‖ := by
  have hPM : M.submatrix e.symm e.symm = permM e * M * (permM e)ᴴ := by
    ext b b'
    rw [mul_permM_conj_apply, permM_mul_apply, Matrix.submatrix_apply]
  have hPn : ‖permM e‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (permM e)
    rw [permM_conj_mul] at h
    nlinarith [norm_nonneg (permM e), norm_one_le α]
  have hPn' : ‖(permM e)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hPn
  rw [hPM]
  apply le_antisymm
  · calc ‖permM e * M * (permM e)ᴴ‖ ≤ ‖permM e * M‖ * ‖(permM e)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖permM e‖ * ‖M‖ * ‖(permM e)ᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * ‖M‖ * 1 := by
          apply mul_le_mul _ hPn' (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hPn (norm_nonneg _)
      _ = ‖M‖ := by ring
  · have hM : M = (permM e)ᴴ * (permM e * M * (permM e)ᴴ) * permM e := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, permM_conj_mul, Matrix.one_mul, Matrix.mul_assoc,
        permM_conj_mul, Matrix.mul_one]
    calc ‖M‖ = ‖(permM e)ᴴ * (permM e * M * (permM e)ᴴ) * permM e‖ := by rw [← hM]
      _ ≤ ‖(permM e)ᴴ * (permM e * M * (permM e)ᴴ)‖ * ‖permM e‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(permM e)ᴴ‖ * ‖permM e * M * (permM e)ᴴ‖ * ‖permM e‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * ‖permM e * M * (permM e)ᴴ‖ * 1 := by
          apply mul_le_mul _ hPn (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hPn' (norm_nonneg _)
      _ = ‖permM e * M * (permM e)ᴴ‖ := by ring


variable {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Moving the control bit behind the query string. -/
def eReg (n : ℕ) (W : Type) : Reg n W ≃ Cube n × (Bool × W) where
  toFun r := (r.2.1, (r.1, r.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv r := rfl
  right_inv p := rfl

abbrev Yreg (n ℓ : ℕ) : Type := UT n × Fock n ℓ

def EFull (n ℓ : ℕ) (W : Type) : Reg n W × Yreg n ℓ ≃ (Cube n × (Bool × W)) × Yreg n ℓ :=
  Equiv.prodCongr (eReg n W) (Equiv.refl _)

lemma onUS_reindex (B : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) :
    (onUS (X := Reg n W) B).submatrix (EFull n ℓ W).symm (EFull n ℓ W).symm =
      onUS (X := Cube n × (Bool × W)) B := by
  ext p q
  simp only [Matrix.submatrix_apply, onUS, Matrix.kroneckerMap_apply]
  congr 1
  simp only [Matrix.one_apply, EFull, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg (fun h' => h ((eReg n W).symm.injective h'))]

lemma kron_reindex (M : Matrix (Reg n W) (Reg n W) ℂ) (N : Matrix (Yreg n ℓ) (Yreg n ℓ) ℂ) :
    (Matrix.kroneckerMap (· * ·) M N).submatrix (EFull n ℓ W).symm (EFull n ℓ W).symm =
      Matrix.kroneckerMap (· * ·) (M.submatrix (eReg n W).symm (eReg n W).symm) N := by
  ext p q
  rfl

lemma norm_le_one_of_unitary {γ : Type} [Fintype γ] [DecidableEq γ] (A : Matrix γ γ ℂ)
    (hA : A ∈ Matrix.unitaryGroup γ ℂ) : ‖A‖ ≤ 1 := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hA
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at h
  nlinarith [norm_nonneg A, norm_one_le γ]

lemma QEge_mul_QE (o d : ℕ) (hd : 1 ≤ d) :
    QEge (n := n) (ℓ := ℓ) (o + d) * QE (o : ℝ) = 0 := by
  unfold QEge QE
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext u
  split_ifs with h1 h2
  · exfalso
    have : ((o + d : ℕ) : ℝ) ≤ (numOdd u : ℝ) := by exact_mod_cast h1
    push_cast at this
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · simp
  · simp
  · simp

end Cor1311Proof

open Cor1311Proof

/-- **Corollary 13.11** (arXiv:2511.09551v2, p. 83). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W]
    [DecidableEq W] (A : Matrix (Reg n W) (Reg n W) ℂ) (hA : A ∈ Matrix.unitaryGroup (Reg n W) ℂ)
    (o R d : ℕ) (hR : (R : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) / 2) (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    opNorm (onUS (QEge (ℓ := ℓ) (o + d)) * query1311 A (R : ℝ) * onUS (QE (o : ℝ))) ≤
      ((2 : ℝ) ^ 14 * (R : ℝ) ^ 5 * d / Real.sqrt ℓ) ^ ((d : ℝ) / 4) := by
  -- split the controlled query into its `b = 1` and `b = 0` parts
  set T : Matrix (Reg n W × Yreg n ℓ) (Reg n W × Yreg n ℓ) ℂ :=
    ∑ y : Cube n, Matrix.kroneckerMap (· * ·) (A * projBY true y) (sandQ (ℓ := ℓ) (R : ℝ) y) with hT
  set F : Matrix (Reg n W × Yreg n ℓ) (Reg n W × Yreg n ℓ) ℂ :=
    ∑ y : Cube n, Matrix.kroneckerMap (· * ·) (A * projBY false y)
      (1 : Matrix (Yreg n ℓ) (Yreg n ℓ) ℂ) with hF
  have hsplit : query1311 A (R : ℝ) = T + F := by
    unfold query1311
    rw [hT, hF, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
  have hF0 : onUS (X := Reg n W) (QEge (ℓ := ℓ) (o + d)) * F * onUS (QE (o : ℝ)) = 0 := by
    rw [hF, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro y _
    unfold onUS
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, QEge_mul_QE o d hd1,
      Matrix.kronecker_zero, Matrix.kronecker_zero]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, hF0, add_zero]
  -- reindex the `b = 1` part into the form of Lemma 13.10
  set Ptrue : Matrix (Reg n W) (Reg n W) ℂ :=
    Matrix.diagonal (fun r => if r.1 = true then 1 else 0) with hPt
  set A' : Matrix (Cube n × (Bool × W)) (Cube n × (Bool × W)) ℂ :=
    (A * Ptrue).submatrix (eReg n W).symm (eReg n W).symm with hA'def
  have hA' : opNorm A' ≤ 1 := by
    rw [opNorm_eq, hA'def, norm_submatrix_equiv]
    have hPn : ‖Ptrue‖ ≤ 1 := by
      rw [hPt, Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro r
      split_ifs <;> simp
    calc ‖A * Ptrue‖ ≤ ‖A‖ * ‖Ptrue‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_le_one_of_unitary A hA) hPn (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hTq : T.submatrix (EFull n ℓ W).symm (EFull n ℓ W).symm = query1310 A' (R : ℝ) := by
    unfold query1310
    rw [hT]
    ext p q
    rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro y _
    show ((Matrix.kroneckerMap (· * ·) (A * projBY true y) (sandQ (ℓ := ℓ) (R : ℝ) y)).submatrix
      (EFull n ℓ W).symm (EFull n ℓ W).symm) p q = _
    rw [kron_reindex]
    congr 2
    rw [hA'def]
    have hD : (Matrix.diagonal (fun a : Cube n × (Bool × W) => if a.1 = y then (1 : ℂ) else 0)) =
        (Matrix.diagonal (fun r : Reg n W => if r.2.1 = y then (1 : ℂ) else 0)).submatrix
          (eReg n W).symm (eReg n W).symm := by
      rw [Matrix.submatrix_diagonal_equiv]
      rfl
    rw [hD, Matrix.submatrix_mul_equiv, Matrix.mul_assoc, hPt, Matrix.diagonal_mul_diagonal]
    congr 2
    unfold projBY
    congr 1
    funext r
    by_cases h1 : r.1 = true <;> by_cases h2 : r.2.1 = y <;> simp [h1, h2]
  have hnorm := norm_submatrix_equiv (EFull n ℓ W)
    (onUS (X := Reg n W) (QEge (ℓ := ℓ) (o + d)) * T * onUS (QE (o : ℝ)))
  rw [opNorm_eq, ← hnorm]
  rw [← Matrix.submatrix_mul_equiv _ _ _ (EFull n ℓ W).symm _,
    ← Matrix.submatrix_mul_equiv _ _ _ (EFull n ℓ W).symm _, onUS_reindex, onUS_reindex, hTq]
  have h := lemma_13_10 n ℓ hn hℓ (Bool × W) A' hA' o R d hR hd1 hdR
  rw [opNorm_eq] at h
  exact h
