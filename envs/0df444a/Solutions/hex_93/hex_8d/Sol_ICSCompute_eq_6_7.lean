-- Prove2me | solution 1 for ICSCompute.eq_6_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:58:36.093535+00:00
-- url     : https://prove2.me/submissions/5c41d63b-7364-454a-b87b-9629d68f1346

import Mathlib
import Definitions.hex_2f.hex_b6.Def_ICSCompute_Tmat

namespace ICSCompute

namespace E67Proof

open QAlgorithms

variable {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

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

end E67Proof

end ICSCompute

open ICSCompute QAlgorithms in
theorem solution {n : ℕ} {E : Fin n → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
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
              (Bsub (Bblk V U i (h x' i)) (x' i) v).conjTranspose) :=
  E67Proof.eq_6_7 V U h

#print axioms solution
