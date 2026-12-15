-- Prove2me | solution 1 for HarrowThesis.UnitaryGates.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:52:07.06875+00:00
-- url     : https://prove2.me/submissions/ee1cda84-e150-4771-89ad-ca13ad2dd6d5

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open HarrowThesis.UnitaryGates

private lemma braket_scaled {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (P Q : Matrix A A ℂ) :
    braket (fun z : A × A => (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * P z.1 z.2)
      (fun z : A × A => (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * Q z.1 z.2)
      = (Fintype.card A : ℂ)⁻¹ * (Pᴴ * Q).trace := by
  have hc : (0:ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have hs : ((((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ)) * (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ)
      = (Fintype.card A : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hc]; push_cast; rfl
  unfold braket
  rw [Matrix.trace, Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', ← hs]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

theorem solution {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (M : Matrix (A × B) (A × B) ℂ) {m : ℕ} (lam : Fin m → ℝ)
    (MA : Fin m → Matrix A A ℂ) (MB : Fin m → Matrix B B ℂ) (hlam : ∀ i, 0 < lam i)
    (hA : ∀ i j, ((MA i)ᴴ * MA j).trace = if i = j then (Fintype.card A : ℂ) else 0)
    (hB : ∀ i j, ((MB i)ᴴ * MB j).trace = if i = j then (Fintype.card B : ℂ) else 0)
    (hM : M = ∑ i, ((Real.sqrt (lam i) : ℝ) : ℂ) • (MA i ⊗ₖ MB i)) :
    ∃ (a : Fin m → A × A → ℂ) (b : Fin m → B × B → ℂ),
      IsSchmidtForm (choiState M) lam a b := by
  have hcA : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcB : (Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun i z => (((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ) : ℂ) * MA i z.1 z.2,
    fun i z => (((Real.sqrt (Fintype.card B : ℝ))⁻¹ : ℝ) : ℂ) * MB i z.1 z.2, hlam, ?_, ?_, ?_⟩
  · intro i j
    rw [braket_scaled, hA]
    split_ifs
    · field_simp
    · simp
  · intro i j
    rw [braket_scaled, hB]
    split_ifs
    · field_simp
    · simp
  · funext z
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ := z
    simp only [choiState, applyGate, prodVec, maxEntVec, Finset.sum_apply, Pi.smul_apply,
      tensorVec, smul_eq_mul]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hM]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
