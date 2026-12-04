-- Prove2me | solution 1 for LockingAccInfo.lemma6_pauliString
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:37:48.882367+00:00
-- url     : https://prove2.me/submissions/2ca81770-f566-4640-9ba9-51fc5220f376

import Mathlib
import Definitions.hex_b7.hex_8f.Def_QMaxCutSDP_Rounding_Pauli
open QMaxCutSDP.Rounding (pauli pauliString)
open scoped Matrix

namespace LockingAccInfo.L6

def prodOp {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun x z => ∏ i, A i (x i) (z i)

lemma pauliString_eq {m : ℕ} (y : Fin m → Fin 4) :
    pauliString y = prodOp (fun i => pauli (y i)) := rfl

lemma prodOp_mul {m : ℕ} (A B : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp A * prodOp B = prodOp (fun i => A i * B i) := by
  ext x w
  simp only [prodOp, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i c => A i (x i) c * B i c (w i))]
  simp [Finset.prod_mul_distrib]

lemma prodOp_trace {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, prodOp]
  rw [Fintype.prod_sum (fun i c => A i c c)]

lemma prodOp_conjTranspose {m : ℕ} (A : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp A)ᴴ = prodOp (fun i => (A i)ᴴ) := by
  ext x z
  simp [prodOp, Matrix.conjTranspose_apply, star_prod]

lemma prodOp_one {m : ℕ} : prodOp (m := m) (fun _ => 1) = 1 := by
  ext x z
  simp only [prodOp, Matrix.one_apply]
  by_cases h : x = z
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma pauli_herm (a : Fin 4) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

lemma pauli_sq (a : Fin 4) : pauli a * pauli a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauli_trace (a : Fin 4) : (pauli a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [pauli, Matrix.trace, Fin.sum_univ_two] <;> norm_num

lemma pauli_trace_mul (a b : Fin 4) :
    ((pauli a)ᴴ * pauli b).trace = if a = b then 2 else 0 := by
  rw [pauli_herm]
  fin_cases a <;> fin_cases b <;>
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma prod_ite {m : ℕ} (p : Fin m → Prop) [DecidablePred p] [Decidable (∀ i, p i)] :
    (∏ i, if p i then (2 : ℂ) else 0) = if ∀ i, p i then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma herm {m : ℕ} (y : Fin m → Fin 4) : (pauliString y)ᴴ = pauliString y := by
  simp [pauliString_eq, prodOp_conjTranspose, pauli_herm]

lemma ps_sq {m : ℕ} (y : Fin m → Fin 4) : pauliString y * pauliString y = 1 := by
  simp [pauliString_eq, prodOp_mul, pauli_sq, prodOp_one]

lemma trace_eq {m : ℕ} (y : Fin m → Fin 4) :
    (pauliString y).trace = (if y = 0 then (2 : ℂ) ^ m else 0) := by
  rw [pauliString_eq, prodOp_trace]
  simp only [pauli_trace]
  rw [prod_ite]
  simp [funext_iff]

lemma trace_mul {m : ℕ} (y y' : Fin m → Fin 4) :
    ((pauliString y)ᴴ * pauliString y').trace = (if y = y' then (2 : ℂ) ^ m else 0) := by
  rw [pauliString_eq, pauliString_eq, prodOp_conjTranspose, prodOp_mul, prodOp_trace]
  simp only [pauli_trace_mul]
  rw [prod_ite]
  simp [funext_iff]

lemma spec_sub {m : ℕ} (y : Fin m → Fin 4) :
    ∀ μ ∈ spectrum ℂ (pauliString y), μ = 1 ∨ μ = -1 := by
  intro μ hμ
  have h2 : μ ^ 2 ∈ spectrum ℂ (pauliString y ^ 2) := spectrum.pow_image_subset _ _ ⟨μ, hμ, rfl⟩
  rw [pow_two (pauliString y), ps_sq, spectrum.one_eq] at h2
  have : μ ^ 2 = 1 := h2
  exact sq_eq_one_iff.mp this

lemma mem_spec {m : ℕ} (y : Fin m → Fin 4) (hy : y ≠ 0) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    s ∈ spectrum ℂ (pauliString y) := by
  rw [spectrum.mem_iff]
  intro hu
  rw [Algebra.algebraMap_eq_smul_one] at hu
  set σ := pauliString y
  have hz : (s • 1 - σ) * (s • 1 + σ) = 0 := by
    have : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [sub_mul, mul_add, mul_add, ps_sq]
    simp [smul_smul, this, Matrix.mul_smul]
    abel
  have hσ : σ = -(s • 1) := by
    have := hu.mul_left_cancel (hz.trans (mul_zero _).symm)
    exact eq_neg_of_add_eq_zero_right this
  have ht : σ.trace = 0 := by rw [trace_eq y, if_neg hy]
  rw [hσ] at ht
  simp at ht
  rcases hs with rfl | rfl <;> simp at ht

end LockingAccInfo.L6

open LockingAccInfo.L6 in
theorem solution (m : ℕ) (y y' : Fin m → Fin 4) :
    (pauliString y)ᴴ = pauliString y ∧
    (pauliString y).trace = (if y = 0 then (2 : ℂ) ^ m else 0) ∧
    ((∀ μ ∈ spectrum ℂ (pauliString y), μ = 1 ∨ μ = -1) ∧
      (y ≠ 0 → spectrum ℂ (pauliString y) = {1, -1})) ∧
    ((pauliString y)ᴴ * pauliString y').trace = (if y = y' then (2 : ℂ) ^ m else 0) := by
  refine ⟨herm y, trace_eq y, ⟨spec_sub y, fun hy => ?_⟩, trace_mul y y'⟩
  apply Set.Subset.antisymm
  · intro μ hμ; simpa using spec_sub y μ hμ
  · intro μ hμ
    exact mem_spec y hy μ (by simpa using hμ)
