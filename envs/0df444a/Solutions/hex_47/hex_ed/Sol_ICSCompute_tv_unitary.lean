-- Prove2me | solution 1 for ICSCompute.tv_unitary
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:59:32.059535+00:00
-- url     : https://prove2.me/submissions/b4f786c9-dd2f-4af0-8fe5-7dd48b510c39

import Mathlib
import Definitions.hex_33.hex_0e.Def_ICSCompute_IsUSOOutmap
import Definitions.hex_2f.hex_b6.Def_ICSCompute_Tmat

namespace ICSCompute

namespace TVProof


open QAlgorithms

variable {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem prod_sum_pi {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (f : (i : Fin n) → κ i → ℂ) :
    ∏ i, ∑ c, f i c = ∑ y : (i : Fin n) → κ i, ∏ i, f i (y i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem qBlock_TV (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n) (x y : Qubits n) :
    qBlock (TV V U h) x y = Bprod V U h x y := by
  ext ε ε'
  simp only [qBlock, TV, connectU, ptraceR, onRE, onRQ, UCmat, Bprod, piTensor, Bsub, Bblk, Ux,
    Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [prod_sum_pi]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← Finset.prod_mul_distrib]

theorem piTensor_mul {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (M N : (i : Fin n) → Matrix (κ i) (κ i) ℂ) :
    piTensor M * piTensor N = piTensor (fun i => M i * N i) := by
  ext a b
  simp only [piTensor, Matrix.of_apply, Matrix.mul_apply]
  rw [prod_sum_pi]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem piTensor_conjT {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (M : (i : Fin n) → Matrix (κ i) (κ i) ℂ) :
    (piTensor M).conjTranspose = piTensor (fun i => (M i).conjTranspose) := by
  ext a b
  simp only [piTensor, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod]

theorem sum_piTensor {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (f : (i : Fin n) → Bool → Matrix (κ i) (κ i) ℂ) :
    ∑ y : Qubits n, piTensor (fun i => f i (y i)) = piTensor (fun i => ∑ v : Bool, f i v) := by
  ext a b
  simp only [piTensor, Matrix.of_apply, Matrix.sum_apply]
  rw [prod_sum_pi]

theorem eq_6_7 {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n) :
    (∀ x y : Qubits n,
        qBlock (TV V U h) x y = ∑ r : Qubits n, (if x = r then (1 : ℂ) else 0) • Bprod V U h r y ∧
          ∑ r : Qubits n, (if x = r then (1 : ℂ) else 0) • Bprod V U h r y = Bprod V U h x y) ∧
      ∀ x x' : Qubits n,
        qBlock (TV V U h * (TV V U h).conjTranspose) x x' =
            ∑ y : Qubits n, qBlock (TV V U h) x y * (qBlock (TV V U h) x' y).conjTranspose ∧
          ∑ y : Qubits n, qBlock (TV V U h) x y * (qBlock (TV V U h) x' y).conjTranspose =
            ∑ y : Qubits n, piTensor (fun i => Bsub (Bblk V U i (h x i)) (x i) (y i) *
              (Bsub (Bblk V U i (h x' i)) (x' i) (y i)).conjTranspose) ∧
          ∑ y : Qubits n, piTensor (fun i => Bsub (Bblk V U i (h x i)) (x i) (y i) *
              (Bsub (Bblk V U i (h x' i)) (x' i) (y i)).conjTranspose) =
            piTensor (fun i => ∑ v : Bool, Bsub (Bblk V U i (h x i)) (x i) v *
              (Bsub (Bblk V U i (h x' i)) (x' i) v).conjTranspose) := by
  have hsel : ∀ x y : Qubits n,
      ∑ r : Qubits n, (if x = r then (1 : ℂ) else 0) • Bprod V U h r y = Bprod V U h x y := by
    intro x y
    simp [ite_smul, Finset.sum_ite_eq]
  refine ⟨fun x y => ⟨by rw [hsel, qBlock_TV], hsel x y⟩, fun x x' => ⟨?_, ?_, ?_⟩⟩
  · ext ε ε'
    simp only [qBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [qBlock_TV, qBlock_TV, Bprod, Bprod, piTensor_conjT, piTensor_mul]
  · exact sum_piTensor (fun i v => Bsub (Bblk V U i (h x i)) (x i) v *
      (Bsub (Bblk V U i (h x' i)) (x' i) v).conjTranspose)


theorem block_sum (W : Matrix (Bool × κ) (Bool × κ) ℂ) (u u' : Bool) :
    ∑ v : Bool, Bsub W u v * (Bsub W u' v).conjTranspose = Bsub (W * W.conjTranspose) u u' := by
  ext e e'
  simp only [Bsub, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]

theorem tv_unitary {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (h : Qubits n → Qubits n) (hh : Eq62 h)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (hU : ∀ i a, U i a ∈ Matrix.unitaryGroup Bool ℂ)
    (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (Bool × E i) ℂ) :
    TV V U h * (TV V U h).conjTranspose = 1 := by
  have hB : ∀ i a, Bblk V U i a * (Bblk V U i a).conjTranspose = 1 := by
    intro i a
    have hk : Matrix.kronecker (U i a) (1 : Matrix (E i) (E i) ℂ) ∈
        Matrix.unitaryGroup (Bool × E i) ℂ :=
      Matrix.kronecker_mem_unitary (hU i a) (Submonoid.one_mem _)
    have hm : Bblk V U i a ∈ Matrix.unitaryGroup (Bool × E i) ℂ := Submonoid.mul_mem _ (hV i) hk
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hm
  ext ⟨x, ε⟩ ⟨x', ε'⟩
  have key := (eq_6_7 V U h).2 x x'
  have hq : (TV V U h * (TV V U h).conjTranspose) (x, ε) (x', ε') =
      qBlock (TV V U h * (TV V U h).conjTranspose) x x' ε ε' := rfl
  rw [hq, key.1, key.2.1, key.2.2]
  simp only [piTensor, Matrix.of_apply]
  by_cases hx : x = x'
  · subst hx
    have : ∀ i, (∑ v : Bool, Bsub (Bblk V U i (h x i)) (x i) v *
        (Bsub (Bblk V U i (h x i)) (x i) v).conjTranspose) = 1 := by
      intro i
      rw [block_sum, hB]
      ext e e'
      simp [Bsub, Matrix.one_apply]
    simp only [this, Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases he : ε = ε'
    · subst he; simp
    · rw [if_neg he]
      obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε' i := by
        by_contra hc; push Not at hc; exact he (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · obtain ⟨i, hi1, hi2⟩ := hh x x' hx
    rw [Matrix.one_apply, if_neg (by simp [hx])]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [← hi2, block_sum, hB]
    simp [Bsub, Matrix.one_apply, hi1]

end TVProof

end ICSCompute

open ICSCompute QAlgorithms in
theorem solution {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (h : Qubits n → Qubits n) (hh : Eq62 h)
    (U : Fin n → Bool → Matrix Bool Bool ℂ) (hU : ∀ i a, U i a ∈ Matrix.unitaryGroup Bool ℂ)
    (V : (i : Fin n) → Matrix (Bool × E i) (Bool × E i) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (Bool × E i) ℂ) :
    TV V U h * (TV V U h).conjTranspose = 1 :=
  TVProof.tv_unitary h hh U hU V hV

#print axioms solution
