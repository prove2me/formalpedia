-- Prove2me | solution 1 for SymBreakQGT.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:43:43.427328+00:00
-- url     : https://prove2.me/submissions/11be1b84-fad9-4ff0-945f-2fd78ed56971

import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
open Matrix SymBreakQGT
open scoped ComplexOrder
noncomputable section
namespace Fq
variable {d : Type} [Fintype d] [DecidableEq d] {ρ : Matrix d d ℂ}

def J (q : ℝ) (ρ B : Matrix d d ℂ) :=
  (q : ℂ) • (ρ * B) + ((1 - q : ℝ) : ℂ) • (B * ρ)

def rot (h : ρ.IsHermitian) := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (star h.eigenvectorUnitary)

lemma rot_apply (h : ρ.IsHermitian) (A : Matrix d d ℂ) (k l : d) :
    rot h A k l = eigEntry h A k l := by
  let U : Matrix d d ℂ := h.eigenvectorUnitary
  change (Uᴴ * A * (star (star h.eigenvectorUnitary) : ↥(unitary (Matrix d d ℂ))).val) k l = _
  rw [star_star, Matrix.mul_assoc]
  simp only [eigEntry, U, Matrix.mul_apply, Matrix.conjTranspose_apply, h.eigenvectorUnitary_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]

lemma rotJ (h : ρ.IsHermitian) (q : ℝ) (B : Matrix d d ℂ) (k l : d) :
    rot h (J q ρ B) k l =
      (mfq q (h.eigenvalues k) (h.eigenvalues l) : ℂ) * rot h B k l := by
  have hh : rot h ρ = diagonal (fun i => (h.eigenvalues i : ℂ)) :=
    h.conjStarAlgAut_star_eigenvectorUnitary
  rw [J, map_add, map_smul, map_smul, map_mul, map_mul, hh, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [mfq, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

lemma inner_rot (h : ρ.IsHermitian) (A B : Matrix d d ℂ) :
    (Aᴴ * B).trace = ∑ k, ∑ l, star (rot h A k l) * rot h B k l := by
  have tr (X : Matrix d d ℂ) : (rot h X).trace = X.trace := by
    let U := star h.eigenvectorUnitary
    change (U.val * X * (star U).val).trace = X.trace
    rw [Matrix.trace_mul_cycle, show (star U).val * U.val = 1 from U.property.1, Matrix.one_mul]
  rw [← tr, map_mul, show rot h Aᴴ = (rot h A)ᴴ from map_star (rot h) A, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma mfq_nn (hρ : ρ.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k l : d) :
    0 ≤ mfq q (hρ.isHermitian.eigenvalues k) (hρ.isHermitian.eigenvalues l) :=
  add_nonneg (mul_nonneg hq.1.le (hρ.eigenvalues_nonneg k))
    (mul_nonneg (sub_nonneg.mpr hq.2.le) (hρ.eigenvalues_nonneg l))

lemma input (hρ : ρ.PosSemidef) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (B : Matrix d d ℂ) :
    fqForm q ρ (J q ρ B) (J q ρ B) = (Bᴴ * J q ρ B).trace := by
  rw [fqForm, dif_pos hρ.isHermitian, inner_rot hρ.isHermitian]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← rot_apply, rotJ]
  rcases (mfq_nn hρ hq k l).eq_or_lt with h|h
  · simp [← h]
  · rw [if_pos h, star_mul, Complex.star_def, Complex.conj_ofReal]
    field_simp

lemma output (hρ : ρ.PosSemidef) (q : ℝ) (A : Matrix d d ℂ) :
    ∃ X : Matrix d d ℂ, fqForm q ρ A A =
      2 * (Xᴴ * A).trace - (Xᴴ * J q ρ X).trace := by
  let h := hρ.isHermitian
  let Z : Matrix d d ℂ := .of fun k l =>
    if 0 < mfq q (h.eigenvalues k) (h.eigenvalues l) then
      rot h A k l / (mfq q (h.eigenvalues k) (h.eigenvalues l) : ℂ) else 0
  refine ⟨(rot h).symm Z, ?_⟩
  rw [fqForm, dif_pos h, inner_rot h, inner_rot h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← rot_apply, rotJ, StarAlgEquiv.apply_symm_apply]
  simp only [Z, Matrix.of_apply]
  split
  · rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  · simp

end Fq

namespace Fq
variable {d e : Type} [Fintype d] [Fintype e] [DecidableEq d] [DecidableEq e]
  {ρ : Matrix d d ℂ} {E : Matrix d d ℂ →ₗ[ℂ] Matrix e e ℂ}

omit [DecidableEq d] [DecidableEq e] in
lemma blocks (hρ : ρ.PosSemidef) (hE : WildeQIT.EntBreaking.IsQuantumChannel E)
    (K L : Matrix d d ℂ) :
    (fromBlocks (E (Kᴴ * ρ * K)) (E (Kᴴ * ρ * L))
      (E (Lᴴ * ρ * K)) (E (Lᴴ * ρ * L))).PosSemidef := by
  let D : Fin 2 → Matrix d d ℂ := ![K,L]
  let B : Matrix d (Fin 2 × d) ℂ := .of fun i j => D j.1 i j.2
  let f : e ⊕ e → Fin 2 × e := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  have h := (hE.1 2 _ (hρ.conjTranspose_mul_mul_same B)).submatrix f
  have hentry (a b : Fin 2) :
      Matrix.of (fun i j => (Bᴴ * ρ * B) (a,i) (b,j)) = (D a)ᴴ * ρ * D b := by
    ext i j
    simp only [B, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  convert h using 1
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply, f, Sum.elim_inl, Sum.elim_inr,
      QAlgorithms.idTensorSuperop, Matrix.of_apply, hentry] <;> rfl

omit [DecidableEq e] in
lemma positive (hρ : ρ.PosSemidef) (hE : WildeQIT.EntBreaking.IsQuantumChannel E) :
    (E ρ).PosSemidef := by
  have h := (blocks hρ hE 1 1).submatrix Sum.inl
  change (E ((1 : Matrix d d ℂ)ᴴ * ρ * 1)).PosSemidef at h
  simpa using h

omit [DecidableEq d] [DecidableEq e] in
lemma bound (hρ : ρ.PosSemidef) (hE : WildeQIT.EntBreaking.IsQuantumChannel E)
    (K L : Matrix d d ℂ) (X Y : Matrix e e ℂ) :
    2 * (Xᴴ * E (Kᴴ * ρ * L) * Y).trace.re ≤
      (Xᴴ * E (Kᴴ * ρ * K) * X).trace.re + (Yᴴ * E (Lᴴ * ρ * L) * Y).trace.re := by
  have h := blocks hρ hE K L
  have he : E (Lᴴ * ρ * K) = (E (Kᴴ * ρ * L))ᴴ := by
    ext i j
    exact (h.isHermitian.apply (.inr i) (.inl j)).symm
  have hh := (Complex.nonneg_iff.mp
    (h.conjTranspose_mul_mul_same (fromRows X (-Y))).trace_nonneg).1
  have hr : (fromRows X (-Y))ᴴ = fromCols Xᴴ (-Yᴴ) := by
    ext i j
    cases j with
    | inl j => rfl
    | inr j => exact star_neg (Y j i)
  rw [Matrix.mul_assoc, hr, fromBlocks_mul_fromRows, fromCols_mul_fromRows, he] at hh
  have hs : (Yᴴ * (E (Kᴴ * ρ * L))ᴴ * X).trace.re =
      (Xᴴ * E (Kᴴ * ρ * L) * Y).trace.re := by
    conv => rhs; rw [← Complex.conj_re, ← Complex.star_def, ← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc,
    Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re, hs] at hh
  linarith


lemma combine {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ : ρ.PosSemidef)
    (hE : WildeQIT.EntBreaking.IsQuantumChannel E) (B : Matrix d d ℂ) (X : Matrix e e ℂ) :
    2 * (Xᴴ * E (J q ρ B)).trace.re ≤
      (Xᴴ * J q (E ρ) X).trace.re + (Bᴴ * J q ρ B).trace.re := by
  have h₁ := bound hρ hE 1 B X 1
  have h₂ := bound hρ hE Bᴴ 1 1 Xᴴ
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
    hE.2] at h₁ h₂
  rw [Matrix.trace_mul_comm (E (B * ρ)) Xᴴ, Matrix.trace_mul_cycle B ρ Bᴴ,
    Matrix.trace_mul_cycle X (E ρ) Xᴴ] at h₂
  simp only [J, map_add, map_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith only [mul_le_mul_of_nonneg_left h₁ hq.1.le, mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq.2.le)]

end Fq

open Fq

theorem solution {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : Matrix d d ℂ) (hρ : IsState ρ)
    (ℰ : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) (hℰ : WildeQIT.EntBreaking.IsQuantumChannel ℰ)
    (A : Matrix d d ℂ) (hA : ∃ B : Matrix d d ℂ, A = (q : ℂ) • (ρ * B) + ((1 - q : ℝ) : ℂ) • (B * ρ)) :
    (fqForm q (ℰ ρ) (ℰ A) (ℰ A)).re ≤ (fqForm q ρ A A).re := by
  obtain ⟨B,rfl⟩ := hA
  change (fqForm q (ℰ ρ) (ℰ (J q ρ B)) (ℰ (J q ρ B))).re ≤ (fqForm q ρ (J q ρ B) (J q ρ B)).re
  obtain ⟨X,hX⟩ := output (positive hρ.1 hℰ) q (ℰ (J q ρ B))
  rw [hX, input hρ.1 hq, Complex.sub_re, Complex.mul_re]
  norm_num
  linarith only [combine hq hρ.1 hℰ B X]
