-- Prove2me | solution 1 for OptQJunta.lemma_2_34
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:07:57.035281+00:00
-- url     : https://prove2.me/submissions/8aa79999-73e0-49ca-a786-8864ff1ea493

import Mathlib
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_b4.hex_48.Def_OptQJunta_infl
import Definitions.hex_98.hex_89.Def_OptQJunta_TestsJunta

set_option autoImplicit false
open QAlgorithms OptQJunta

namespace OQJ234

noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_add (a b : Bool) : sg (a + b) = sg a * sg b := by
  cases a <;> cases b <;> norm_num [sg] <;> rfl

lemma sg_sum {ι : Type} (s : Finset ι) (g : ι → Bool) : sg (∑ i ∈ s, g i) = ∏ i ∈ s, sg (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add, ih]

lemma chi_eq {n : ℕ} (S : Finset (Fin n)) (x : Qubits n) : chi S x = ∏ i ∈ S, sg (x i) := by
  unfold chi sg
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma sg_dot {n : ℕ} (j z : Qubits n) :
    sg (dotBits j z) = chi (Finset.univ.filter fun i => z i = true) j := by
  rw [dotBits, sg_sum, chi_eq, Finset.prod_filter]
  apply Finset.prod_congr rfl; intro k _
  cases j k <;> cases z k <;> simp [sg]

lemma hH {n : ℕ} (j i : Qubits n) :
    hadamardN n j i = (((Real.sqrt 2)⁻¹ ^ n * sg (dotBits i j) : ℝ) : ℂ) := by
  simp only [hadamardN, Matrix.of_apply, sg]
  split_ifs <;> push_cast <;> ring

lemma dot_zero {n : ℕ} (j : Qubits n) : dotBits j (fun _ => false) = false := by
  unfold dotBits; simp only [Bool.and_false]; exact Finset.sum_const_zero

lemma dot_zero' {n : ℕ} (j : Qubits n) : dotBits (fun _ => false) j = false := by
  unfold dotBits; simp only [Bool.false_and]; exact Finset.sum_const_zero

lemma c2 (n : ℕ) : (Real.sqrt 2)⁻¹ ^ n * (Real.sqrt 2)⁻¹ ^ n = ((2 : ℝ) ^ n)⁻¹ := by
  rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]

lemma part1_pt {n : ℕ} (f : Qubits n → Bool) (z : Qubits n) :
    (act (hadamardN n * phaseOracle f * hadamardN n) (zeroKet n)) z =
      (∑ S : Finset (Fin n), ((fourierSign f S : ℝ) : ℂ) • ket (fun i => decide (i ∈ S))) z := by
  simp [act, zeroKet, ket, Matrix.mul_apply, phaseOracle, Matrix.diagonal_apply]
  set Sz := Finset.univ.filter fun i => z i = true
  rw [Finset.sum_eq_single Sz]
  · rw [Pi.single_apply, if_pos (by funext i; simp [Sz]), mul_one]
    unfold fourierSign
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [hH, hH, dot_zero']
    have hr : ((Real.sqrt 2)⁻¹ ^ n * sg (dotBits x z)) * ((Real.sqrt 2)⁻¹ ^ n * sg false) =
        ((2 : ℝ) ^ n)⁻¹ * chi Sz x := by
      rw [sg_dot, ← c2 n]; simp only [sg]; norm_num; ring
    unfold signFn
    split_ifs with hf
    · have h2 : -(((Real.sqrt 2)⁻¹ ^ n * sg (dotBits x z)) * ((Real.sqrt 2)⁻¹ ^ n * sg false)) =
          ((2 : ℝ) ^ n)⁻¹ * (-1 * chi Sz x) := by rw [hr]; ring
      have h3 := congrArg Complex.ofReal h2
      push_cast at h3 ⊢
      linear_combination h3
    · have h2 : (((Real.sqrt 2)⁻¹ ^ n * sg (dotBits x z)) * ((Real.sqrt 2)⁻¹ ^ n * sg false)) =
          ((2 : ℝ) ^ n)⁻¹ * (1 * chi Sz x) := by rw [hr]; ring
      have h3 := congrArg Complex.ofReal h2
      push_cast at h3 ⊢
      linear_combination h3
  · intro S _ hS
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h; apply hS
    ext i; simp only [Sz, Finset.mem_filter, Finset.mem_univ, true_and]; rw [congrFun h i]; simp
  · simp

lemma dot_comm {n : ℕ} (i j : Qubits n) : dotBits i j = dotBits j i := by
  unfold dotBits; simp_rw [Bool.and_comm]

lemma H_herm (n : ℕ) : (hadamardN n).conjTranspose = hadamardN n := by
  ext j i
  rw [Matrix.conjTranspose_apply, hH, hH, dot_comm, Complex.star_def, Complex.conj_ofReal]

lemma U_herm {n : ℕ} (f : Qubits n → Bool) : (phaseOracle f).conjTranspose = phaseOracle f := by
  unfold phaseOracle
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext i; split_ifs with h <;> simp [h]

lemma part3_pt {n : ℕ} (f : Qubits n → Bool) (W : Type) [Fintype W] [DecidableEq W] (x : Qubits n)
    (φ : EuclideanSpace ℂ W) (y : Qubits n) (b : Bool) (w : W) :
    (act (Matrix.kronecker (xorOracle f) (1 : Matrix W W ℂ))
            (tensorVec (tensorVec (ket x) minusKet) φ)) ((y, b), w) =
          (((signFn f x : ℝ) : ℂ) • tensorVec (tensorVec (ket x) minusKet) φ) ((y, b), w) := by
  simp [act, tensorVec, Matrix.mulVec, dotProduct, Matrix.kronecker, xorOracle, Matrix.one_apply, ket, minusKet, Fintype.sum_prod_type]
  by_cases hy : y = x
  · subst hy
    cases b <;> cases hfx : f y <;> simp [signFn, hfx] <;> simp (config := {decide := true})
  · simp [hy]

theorem main {n : ℕ} (f : Qubits n → Bool) :
    act (hadamardN n * phaseOracle f * hadamardN n) (zeroKet n) =
        ∑ S : Finset (Fin n), ((fourierSign f S : ℝ) : ℂ) • ket (fun i => decide (i ∈ S)) ∧
      (hadamardN n * phaseOracle f * hadamardN n).conjTranspose =
        hadamardN n * phaseOracle f * hadamardN n ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (x : Qubits n) (φ : EuclideanSpace ℂ W),
        act (Matrix.kronecker (xorOracle f) (1 : Matrix W W ℂ))
            (tensorVec (tensorVec (ket x) minusKet) φ) =
          ((signFn f x : ℝ) : ℂ) • tensorVec (tensorVec (ket x) minusKet) φ := by
  refine ⟨?_, ?_, ?_⟩
  · ext z; exact part1_pt f z
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, H_herm, U_herm, Matrix.mul_assoc]
  · intro W _ _ x φ
    ext ⟨⟨y, b⟩, w⟩
    exact part3_pt f W x φ y b w

end OQJ234

open QAlgorithms OptQJunta in
theorem solution {n : ℕ} (hn : 1 ≤ n) (f : Qubits n → Bool) :
    act (hadamardN n * phaseOracle f * hadamardN n) (zeroKet n) =
        ∑ S : Finset (Fin n), ((fourierSign f S : ℝ) : ℂ) • ket (fun i => decide (i ∈ S)) ∧
      (hadamardN n * phaseOracle f * hadamardN n).conjTranspose =
        hadamardN n * phaseOracle f * hadamardN n ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (x : Qubits n) (φ : EuclideanSpace ℂ W),
        act (Matrix.kronecker (xorOracle f) (1 : Matrix W W ℂ))
            (tensorVec (tensorVec (ket x) minusKet) φ) =
          ((signFn f x : ℝ) : ℂ) • tensorVec (tensorVec (ket x) minusKet) φ :=
  OQJ234.main f

#print axioms solution
