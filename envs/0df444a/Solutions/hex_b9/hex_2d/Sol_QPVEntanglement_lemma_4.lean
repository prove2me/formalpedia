-- Prove2me | solution 1 for QPVEntanglement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:38.179467+00:00
-- url     : https://prove2.me/submissions/7b5fbd00-69f3-48ed-a160-5f0f385f2f51

import Mathlib
import Definitions.hex_0e.hex_a9.Def_QPVEntanglement_flaggedState
import Definitions.hex_c6.hex_70.Def_QPVEntanglement_bb84TestProb

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QPVEntanglement

noncomputable def psiMinusVec : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then 0 else if p.1 = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else -((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem hi : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem hi4 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 = 1 / 4 := by
  have : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 4 =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 := by ring
  rw [this, hi]; norm_num

theorem piXX_apply (a b : Fin 2 × Fin 2) :
    piXX a b = (if a = b then 1 / 2 else 0) + (if a.1 ≠ b.1 ∧ a.2 ≠ b.2 then 1 / 2 else 0) := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [piXX, piZZ, hadamard, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal_apply] <;>
    ring_nf <;> rw [hi4] <;> norm_num

/-- `I + Φ⁺ − Π_Z − Π_X = |Ψ⁻⟩⟨Ψ⁻|`. -/
theorem bell_identity :
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + phiPlus - piZZ - piXX =
      Matrix.vecMulVec psiMinusVec (star psiMinusVec) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.sub_apply, piXX_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [phiPlus, phiPlusVec, psiMinusVec, piZZ, Matrix.vecMulVec_apply] <;> (try rw [hi]) <;> norm_num

theorem trace_vecMulVec_star_mul (v : Fin 2 × Fin 2 → ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (Matrix.vecMulVec v (star v) * ρ).trace = star v ⬝ᵥ ρ *ᵥ v := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm, Matrix.dotProduct_mulVec]

/-- The single-state inequality `2 p − 1 ≤ ⟨Φ⁺|ρ|Φ⁺⟩`. -/
theorem single (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hρ : IsDensity ρ) :
    2 * bb84TestProb ρ - 1 ≤ bellOverlap ρ := by
  have h0 : 0 ≤ (star psiMinusVec ⬝ᵥ ρ *ᵥ psiMinusVec) := hρ.1.dotProduct_mulVec_nonneg _
  have h1 : (0 : ℝ) ≤ (star psiMinusVec ⬝ᵥ ρ *ᵥ psiMinusVec).re := (Complex.nonneg_iff.1 h0).1
  rw [← trace_vecMulVec_star_mul, ← bell_identity] at h1
  have hF : bellOverlap ρ = (phiPlus * ρ).trace.re := by
    rw [bellOverlap, phiPlus, trace_vecMulVec_star_mul]
  simp only [sub_mul, add_mul, one_mul, Matrix.trace_sub, Matrix.trace_add, hρ.2,
    Complex.sub_re, Complex.add_re, Complex.one_re] at h1
  rw [hF, bb84TestProb]
  linarith

end QPVEntanglement

open QPVEntanglement in
theorem solution {X : Type*} [Fintype X] (q : X → ℝ)
    (ρ : X → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hq : IsProbVec q)
    (hρ : ∀ x, IsDensity (ρ x)) :
    2 * (∑ x, q x * bb84TestProb (ρ x)) - 1 ≤ ∑ x, q x * bellOverlap (ρ x) := by
  have h : ∑ x, q x * (2 * bb84TestProb (ρ x) - 1) ≤ ∑ x, q x * bellOverlap (ρ x) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (single (ρ x) (hρ x)) (hq.1 x)
  have e : ∑ x, q x * (2 * bb84TestProb (ρ x) - 1) =
      2 * (∑ x, q x * bb84TestProb (ρ x)) - 1 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq.2, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← e]; exact h
