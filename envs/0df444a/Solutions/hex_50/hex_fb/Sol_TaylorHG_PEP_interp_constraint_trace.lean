-- Prove2me | solution 1 for TaylorHG.PEP.interp_constraint_trace
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:39:24.743717+00:00
-- url     : https://prove2.me/submissions/dd968b75-070a-42fc-9d87-da960f6bde18

import Mathlib
import Definitions.hex_11.hex_98.Def_TaylorHG_PEP_SDP

open TaylorHG.PEP

theorem taylorHG_trace_outer {d n : ℕ} (col : Fin n → EuclideanSpace ℝ (Fin d))
    (v w : Fin n → ℝ) :
    (Matrix.of (fun a b => inner ℝ (col a) (col b)) * outer v w).trace =
      inner ℝ (∑ a, w a • col a) (∑ b, v b • col b) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, outer,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem taylorHG_sum_sub {d n : ℕ} (col : Fin n → EuclideanSpace ℝ (Fin d))
    (v w : Fin n → ℝ) :
    ∑ a, (v - w) a • col a = ∑ a, v a • col a - ∑ a, w a • col a := by
  simp [sub_smul, Finset.sum_sub_distrib]

theorem solution {d N : ℕ} (μ L : NNReal) (hμL : μ < L)
    (H : Matrix (Fin N) (Fin N) ℝ)
    (col : Fin (N + 2) → EuclideanSpace ℝ (Fin d))
    (fv : Fin (N + 1) → ℝ) :
    (∀ i j : Option (Fin (N + 1)),
      TaylorHG.PEP.InterpIneq μ (L : ENNReal) (TaylorHG.PEP.pointOf H col)
        (TaylorHG.PEP.gradOf col) (TaylorHG.PEP.fext fv) i j ↔
        TaylorHG.PEP.fext fv j - TaylorHG.PEP.fext fv i +
          (TaylorHG.PEP.gramOf col * TaylorHG.PEP.Amat μ L H i j).trace ≤ 0) ∧
    (TaylorHG.PEP.gramOf col * TaylorHG.PEP.ARmat N).trace =
      ‖col (Fin.last (N + 1))‖ ^ 2 ∧
    (∀ i : Fin (N + 1),
      TaylorHG.PEP.pointOf H col (some i) = col (Fin.last (N + 1)) -
        ∑ k : Fin (N + 1), TaylorHG.PEP.hcoef H i k • col (Fin.castSucc k)) := by
  have hG : gramOf col = Matrix.of (fun a b => inner ℝ (col a) (col b)) := rfl
  have hL : (0 : ℝ) < (L : ℝ) - μ := sub_pos.mpr hμL
  have hL0 : (0 : ℝ) < (L : ℝ) := lt_of_le_of_lt μ.2 hμL
  refine ⟨fun i j => ?_, ?_, fun i => ?_⟩
  · have hℓ : (((L : ENNReal))⁻¹).toReal = (L : ℝ)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.coe_toReal]
    simp only [InterpIneq, hℓ, Amat, hG, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
      Matrix.trace_add, taylorHG_trace_outer, taylorHG_sum_sub, smul_eq_mul]
    change _ ≤ _ - _ - inner ℝ (∑ a, uvec j a • col a)
      ((∑ a, hvec H i a • col a) - ∑ a, hvec H j a • col a) ↔ _
    change (1 / (2 * (1 - (μ : ℝ) * (L : ℝ)⁻¹))) *
      ((L : ℝ)⁻¹ * ‖(∑ a, uvec i a • col a) - ∑ a, uvec j a • col a‖ ^ 2 +
        (μ : ℝ) * ‖(∑ a, hvec H i a • col a) - ∑ a, hvec H j a • col a‖ ^ 2 -
        2 * ((μ : ℝ) * (L : ℝ)⁻¹) * inner ℝ ((∑ a, uvec j a • col a) - ∑ a, uvec i a • col a)
          ((∑ a, hvec H j a • col a) - ∑ a, hvec H i a • col a)) ≤ _ ↔ _
    generalize ∑ a, uvec i a • col a = gi
    generalize ∑ a, uvec j a • col a = gj
    generalize ∑ a, hvec H i a • col a = xi
    generalize ∑ a, hvec H j a • col a = xj
    generalize fext fv i = fi
    generalize fext fv j = fj
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have e1 : inner ℝ (xi - xj) gj = inner ℝ gj (xi - xj) := real_inner_comm _ _
    have e2 : inner ℝ (xj - xi) gi = inner ℝ gi (xj - xi) := real_inner_comm _ _
    have e3 : inner ℝ (gj - gi) (xj - xi) = inner ℝ gj (xj - xi) - inner ℝ gi (xj - xi) :=
      inner_sub_left _ _ _
    have e4 : inner ℝ gj (xj - xi) = - inner ℝ gj (xi - xj) := by
      rw [← inner_neg_right, neg_sub]
    rw [e1, e2, e3, e4]
    generalize inner ℝ gj (xi - xj) = a
    generalize inner ℝ gi (xj - xi) = b
    generalize inner ℝ (gi - gj) (gi - gj) = c
    generalize inner ℝ (xi - xj) (xi - xj) = e
    have key : 1 / (2 * (1 - (μ : ℝ) * (L : ℝ)⁻¹)) * ((L : ℝ)⁻¹ * c + μ * e -
        2 * (μ * (L : ℝ)⁻¹) * (-a - b)) - (fi - fj - a) =
        fj - fi + 1 / 2 * ((L : ℝ) / (L - μ) * (a + a) + 1 / (L - μ) * c +
          μ / (L - μ) * (b + b) + L * μ / (L - μ) * e) := by
      have h1 : 1 - (μ : ℝ) * (L : ℝ)⁻¹ = ((L : ℝ) - μ) / L := by field_simp
      rw [h1]
      field_simp
      ring
    rw [← sub_nonpos, key]
  · rw [ARmat, hG, taylorHG_trace_outer, real_inner_self_eq_norm_sq]
    congr 2
    rw [Finset.sum_eq_single (Fin.last (N + 1))] <;> simp +contextual
  · simp only [pointOf, hvec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, mul_smul]
    congr 1
    · rw [Finset.sum_eq_single (Fin.last (N + 1))] <;> simp +contextual
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.smul_sum, Finset.sum_eq_single (Fin.castSucc k)] <;> simp +contextual
