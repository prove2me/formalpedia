-- Prove2me | solution 1 for QSampVerif.runLayered_preserves_born_weight
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:25:58.289938+00:00
-- url     : https://prove2.me/submissions/8db192da-a3ee-4249-8490-f4570f912d34

import Definitions.hex_2a.hex_7f.Def_QAlgorithms_Defs_Complexity

set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private noncomputable def bornWeight {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ :=
  ∑ y, ‖ψ y‖ ^ 2

private lemma bornWeight_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (ψ : β → ℂ) : bornWeight (ψ ∘ e) = bornWeight ψ :=
  Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma bornWeight_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (ψ : α → ℂ) :
    bornWeight (U *ᵥ ψ) = bornWeight ψ := by
  have h (φ : α → ℂ) : bornWeight φ = (star φ ⬝ᵥ φ).re := by
    simp [bornWeight, dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [h, h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

private lemma bornWeight_apply1 {n : ℕ} (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1)
    (i : Fin n) (ψ : QState n) : bornWeight (apply1 U i ψ) = bornWeight ψ := by
  let e := Equiv.funSplitAt i Bool
  rw [← bornWeight_reindex e.symm (apply1 U i ψ), ← bornWeight_reindex e.symm ψ]
  simp only [bornWeight, Function.comp_apply, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro r _
  have h_recombine (b c : Bool) :
      Function.update (e.symm (b, r)) i c = e.symm (c, r) := by
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    apply Prod.ext
    · simp [e, Equiv.funSplitAt]
    · funext j
      simp [e, Equiv.funSplitAt, j.property]
  have h_read (b : Bool) : e.symm (b, r) i = b := by
    simp [e, Equiv.funSplitAt]
  simpa only [bornWeight, apply1, h_read, h_recombine, Matrix.mulVec, dotProduct] using
    bornWeight_mulVec U hU (fun b => ψ (e.symm (b, r)))

private lemma hMat_unitary : hMatᴴ * hMat = 1 := by
  rw [show hMat = hadamard by
    ext a b
    cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]]
  rw [show hadamardᴴ = hadamard by
    ext a b
    cases a <;> cases b <;> simp [hadamard, Complex.conj_ofReal, ← Complex.ofReal_inv]]
  exact hadamard_mul_self

private lemma sMat_unitary : sMatᴴ * sMat = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [sMat, Matrix.mul_apply]

private lemma tMat_unitary : tMatᴴ * tMat = 1 := by
  have hPhase : ‖Complex.exp (Complex.I * Real.pi / 4)‖ = 1 := by
    rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  ext a b
  cases a <;> cases b <;>
    simp [tMat, Matrix.mul_apply, Complex.conj_mul', hPhase]

private lemma xMat_unitary : xMatᴴ * xMat = 1 := by
  ext a b
  cases a <;> cases b <;> simp [xMat, Matrix.mul_apply]

private lemma bornWeight_cnot {n : ℕ} (i j : Fin n) (hij : i ≠ j) (ψ : QState n) :
    bornWeight (cnotState i j hij ψ) = bornWeight ψ := by
  let flip (x : Qubits n) := Function.update x j (xor (x j) (x i))
  have hflip : Function.Involutive flip := by
    intro x
    funext k
    by_cases h : k = j
    · subst k
      simp only [flip, Function.update_self, Function.update_of_ne hij]
      cases x i <;> cases x j <;> rfl
    · simp [flip, Function.update_of_ne h]
  exact bornWeight_reindex hflip.toPerm ψ

private lemma bornWeight_instr {n : ℕ} (g : Instr n) (ψ : QState n) :
    bornWeight (g.apply ψ) = bornWeight ψ := by
  cases g with
  | h i => exact bornWeight_apply1 hMat hMat_unitary i ψ
  | s i => exact bornWeight_apply1 sMat sMat_unitary i ψ
  | t i => exact bornWeight_apply1 tMat tMat_unitary i ψ
  | x i => exact bornWeight_apply1 xMat xMat_unitary i ψ
  | cnot i j hij => exact bornWeight_cnot i j hij ψ

private lemma bornWeight_runLayer {n : ℕ} (c : List (Instr n)) (ψ : QState n) :
    bornWeight (runLayer c ψ) = bornWeight ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g c ih =>
    exact (ih (g.apply ψ)).trans (bornWeight_instr g ψ)

end QSampVerif

open QSampVerif
open QAlgorithms.Complexity

theorem solution {n : ℕ} (c : Layered n) (ψ : QState n) :
    (∑ y, ‖runLayered c ψ y‖ ^ 2) = ∑ y, ‖ψ y‖ ^ 2 := by
  change bornWeight (runLayered c ψ) = bornWeight ψ
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    exact (ih (runLayer l ψ)).trans (bornWeight_runLayer l ψ)

