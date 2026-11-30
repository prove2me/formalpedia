-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pauli_born_distribution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:12:19.071137+00:00
-- url     : https://prove2.me/submissions/d7780507-9a10-479e-b325-9a883caa7dbc

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.BPaux
open QuantumOnePCA369.PauliPCA
theorem z2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact this c
theorem sum_z2 (f : ZMod 2 → ℂ) : ∑ w : ZMod 2, f w = f 0 + f 1 := Fin.sum_univ_two f
theorem obs_sq (b : PauliBasis) : b.obs * b.obs = 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  ext i j
  rcases z2_cases i with rfl | rfl <;> rcases z2_cases j with rfl | rfl <;> cases b <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, sgn, Matrix.mul_apply, sum_z2, h11, h10, h01,
      Matrix.one_apply, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem obs_herm (b : PauliBasis) : b.obsᴴ = b.obs := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  ext i j
  rcases z2_cases i with rfl | rfl <;> rcases z2_cases j with rfl | rfl <;> cases b <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, sgn, conjTranspose_apply, h11, h10, h01,
      show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem obs_trace (b : PauliBasis) : b.obs.trace = 0 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  cases b <;> simp [Matrix.trace, PauliBasis.obs, pauliX, pauliY, pauliZ, sgn, sum_z2, h10, h01,
      show (1 : ZMod 2) + 1 = 0 from by decide,
      show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem sgn_sq (y : ZMod 2) : sgn y * sgn y = 1 := by
  rcases z2_cases y with rfl | rfl <;>
    simp [sgn, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem sgn_star (y : ZMod 2) : star (sgn y) = sgn y := by
  rcases z2_cases y with rfl | rfl <;>
    simp [sgn, show (1 : ZMod 2).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl]
theorem proj_facts (b : PauliBasis) (y : ZMod 2) :
    (b.proj y)ᴴ = b.proj y ∧ b.proj y * b.proj y = b.proj y ∧ (b.proj y).trace = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [PauliBasis.proj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      obs_herm, sgn_star]
    simp
  · simp only [PauliBasis.proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_smul, obs_sq]
    have hs := sgn_sq y
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (1 / 4 * (1 : Matrix (ZMod 2) (ZMod 2) ℂ) i j) * hs
  · simp [PauliBasis.proj, trace_add, trace_smul, obs_trace]
theorem proj_sum (b : PauliBasis) : ∑ y : ZMod 2, b.proj y = 1 := by
  rw [show (∑ y : ZMod 2, b.proj y) = b.proj 0 + b.proj 1 from Fin.sum_univ_two _]
  simp only [PauliBasis.proj, sgn, show (1 : ZMod 2).val = 1 from rfl,
    show (0 : ZMod 2).val = 0 from rfl]
  ext i j; simp [Matrix.add_apply, Matrix.smul_apply]; ring
theorem tensorQ_mul {n : ℕ} (M N : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ M * tensorQ N = tensorQ (fun j => M j * N j) := by
  ext a b
  simp only [tensorQ, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
theorem tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp only [tensorQ, conjTranspose_apply, star_prod]
theorem tensorQ_sum {n : ℕ} (F : Fin n → ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
    ∑ y : Bits n, tensorQ (fun j => F j (y j)) = tensorQ (fun j => ∑ v, F j v) := by
  ext a b
  simp only [tensorQ, Matrix.sum_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
theorem tensorQ_one {n : ℕ} : tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Finset.prod_ite_zero]
  by_cases h : a = b
  · subst h; simp
  · have : ¬ ∀ j ∈ Finset.univ, a j = b j := fun hh => h (funext fun j => hh j (Finset.mem_univ j))
    rw [if_neg this, if_neg h]
theorem born_distribution {n : ℕ} (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ) :
    (∀ y : Bits n, (tensorQ (fun j => (θ j).proj (y j)))ᴴ = tensorQ (fun j => (θ j).proj (y j)) ∧
      tensorQ (fun j => (θ j).proj (y j)) * tensorQ (fun j => (θ j).proj (y j)) =
        tensorQ (fun j => (θ j).proj (y j))) ∧
    ∑ y : Bits n, tensorQ (fun j => (θ j).proj (y j)) = 1 ∧
    ∑ y : Bits n, bornProb ρ θ y = (ρ.trace).re ∧
    (ρ.PosSemidef → ∀ y, 0 ≤ bornProb ρ θ y) := by
  have hP : ∀ y : Bits n, (tensorQ (fun j => (θ j).proj (y j)))ᴴ =
      tensorQ (fun j => (θ j).proj (y j)) ∧
      tensorQ (fun j => (θ j).proj (y j)) * tensorQ (fun j => (θ j).proj (y j)) =
        tensorQ (fun j => (θ j).proj (y j)) := by
    intro y
    refine ⟨?_, ?_⟩
    · rw [tensorQ_conjTranspose]; congr 1; funext j; exact (proj_facts _ _).1
    · rw [tensorQ_mul]; congr 1; funext j; exact (proj_facts _ _).2.1
  have hsum : ∑ y : Bits n, tensorQ (fun j => (θ j).proj (y j)) = 1 := by
    rw [tensorQ_sum (fun j v => (θ j).proj v)]
    simp only [proj_sum]
    exact tensorQ_one
  refine ⟨hP, hsum, ?_, ?_⟩
  · simp only [bornProb]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one]
  · intro hρ y
    simp only [bornProb]
    set P := tensorQ (fun j => (θ j).proj (y j))
    have h1 : ρ * P = ρ * P * P := by rw [Matrix.mul_assoc, (hP y).2]
    have h2 : (ρ * P).trace = (Pᴴ * ρ * P).trace := by
      rw [h1, Matrix.trace_mul_comm (ρ * P) P, (hP y).1, Matrix.mul_assoc]
    rw [h2]
    exact (Complex.nonneg_iff.1 (hρ.conjTranspose_mul_mul_same P).trace_nonneg).1
end QuantumOnePCA369.PauliPCA.BPaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n : ℕ} (θ : PauliSetting n) (ρ : Matrix (Bits n) (Bits n) ℂ), (∀ y : Bits n, (tensorQ (fun j => (θ j).proj (y j)))ᴴ = tensorQ (fun j => (θ j).proj (y j)) ∧ tensorQ (fun j => (θ j).proj (y j)) * tensorQ (fun j => (θ j).proj (y j)) = tensorQ (fun j => (θ j).proj (y j))) ∧ ∑ y : Bits n, tensorQ (fun j => (θ j).proj (y j)) = 1 ∧ ∑ y : Bits n, bornProb ρ θ y = (ρ.trace).re ∧ (ρ.PosSemidef → ∀ y, 0 ≤ bornProb ρ θ y) := by
  intro n θ ρ
  exact QuantumOnePCA369.PauliPCA.BPaux.born_distribution θ ρ
