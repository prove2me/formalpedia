-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_autonomous_ode
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:15:18.702367+00:00
-- url     : https://prove2.me/submissions/929f6b69-3b1f-4119-a906-0aff528800dd

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_55.hex_bd.Thm_SmoothAmbEq_Gaussian_appendix_F_transformed_system
import Theorems.hex_eb.hex_2a.Thm_SmoothAmbEq_Gaussian_appendix_F_eq_F_9

open Set
open SmoothAmbEq.Gaussian

namespace AutoF

lemma alg {σ ζT x α : ℝ} (hα : α ≠ 1) (h1 : 0 < 1 + x) (h2 : 0 < 1 + α * x) (hσ : σ ≠ 0)
    (hζ : 0 < ζT) :
    (1 + x) ^ 2 * (1 + α * x) / (ζT⁻¹ * Real.exp (x / (1 + x)) * (1 + x) ^ (α / (α - 1))
        * (1 + α * x) ^ (-(1 / (α - 1)))) / σ ^ 2
      = ζT / σ ^ 2 * Real.exp (-(x / (1 + x))) * (1 + x) ^ ((α - 2) / (α - 1))
        * (1 + α * x) ^ (α / (α - 1)) := by
  have hα' : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have ha : (1 + x) ^ ((α - 2) / (α - 1)) = (1 + x) ^ 2 / (1 + x) ^ (α / (α - 1)) := by
    rw [show (α - 2) / (α - 1) = (2 : ℝ) - α / (α - 1) by field_simp; ring, Real.rpow_sub h1,
      Real.rpow_two]
  have hb : (1 + α * x) ^ (α / (α - 1)) = (1 + α * x) * (1 + α * x) ^ (1 / (α - 1)) := by
    rw [show α / (α - 1) = 1 + 1 / (α - 1) by field_simp; ring, Real.rpow_add h2, Real.rpow_one]
  have hc : (1 + α * x) ^ (-(1 / (α - 1))) = ((1 + α * x) ^ (1 / (α - 1)))⁻¹ :=
    Real.rpow_neg h2.le _
  rw [ha, hb, hc, Real.exp_neg]
  have p1 : 0 < (1 + x) ^ (α / (α - 1)) := Real.rpow_pos_of_pos h1 _
  have p2 : 0 < (1 + α * x) ^ (1 / (α - 1)) := Real.rpow_pos_of_pos h2 _
  have p3 := Real.exp_pos (x / (1 + x))
  field_simp

theorem autonomous (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃) (hα : M.α ≠ 1)
    (h1 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.ζ t * m₂ t)
    (h2 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.α * (M.ζ t * m₂ t)) :
    (∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => M.ζ s * m₂ s)
      (M.ζ M.T / M.σ ^ 2 * Real.exp (-(M.ζ t * m₂ t / (1 + M.ζ t * m₂ t)))
        * (1 + M.ζ t * m₂ t) ^ ((M.α - 2) / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (M.α / (M.α - 1))) (Icc 0 M.T) t) ∧
    (∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => -(M.ζ (M.T - s) * m₂ (M.T - s)))
      (M.ζ M.T / M.σ ^ 2 * ψ M (-(M.ζ (M.T - t) * m₂ (M.T - t)))) (Icc 0 M.T) t) ∧
    -(M.ζ (M.T - 0) * m₂ (M.T - 0)) = 0 := by
  obtain ⟨hder, hT2, -⟩ := appendix_F_transformed_system M m₂ m₃ h
  have hF9 := appendix_F_eq_F_9 M m₂ m₃ h hα h1 h2
  have hσ := M.hσ
  have hTm : M.T ∈ Icc 0 M.T := ⟨M.hT.le, le_rfl⟩
  have hζT : 0 < M.ζ M.T := by
    have := h.1 M.T hTm
    have hT3 : m₃ M.T = 0 := h.2.2.2.2
    rw [hT3, mul_zero, sub_zero] at this; exact inv_pos.mp this
  have part1 : ∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => M.ζ s * m₂ s)
      (M.ζ M.T / M.σ ^ 2 * Real.exp (-(M.ζ t * m₂ t / (1 + M.ζ t * m₂ t)))
        * (1 + M.ζ t * m₂ t) ^ ((M.α - 2) / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (M.α / (M.α - 1))) (Icc 0 M.T) t := by
    intro t ht
    obtain ⟨-, -, dx, -⟩ := hder t ht
    refine dx.congr_deriv ?_
    rw [hF9 t ht]
    exact alg hα (h1 t ht) (h2 t ht) hσ.ne' hζT
  refine ⟨part1, fun t ht => ?_, by rw [sub_zero, hT2, neg_zero]⟩
  have hTt : M.T - t ∈ Icc 0 M.T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg := part1 (M.T - t) hTt
  have hf : HasDerivWithinAt (fun s => M.T - s) (-1) (Icc 0 M.T) t := by
    simpa using ((hasDerivAt_id t).const_sub M.T).hasDerivWithinAt
  have hmaps : MapsTo (fun s => M.T - s) (Icc 0 M.T) (Icc 0 M.T) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc := (hg.comp t hf hmaps).neg
  refine hc.congr_deriv ?_
  set y := M.ζ (M.T - t) * m₂ (M.T - t) with hy
  simp only [ψ]
  have e1 : -y / (1 - -y) = -(y / (1 + y)) := by rw [sub_neg_eq_add, neg_div]
  have e2 : (1 : ℝ) - -y = 1 + y := by ring
  have e3 : (1 : ℝ) - M.α * -y = 1 + M.α * y := by ring
  rw [e1, e2, e3]
  ring

end AutoF

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃)
    (hα : M.α ≠ 1)
    (h1 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.ζ t * m₂ t)
    (h2 : ∀ t ∈ Icc 0 M.T, 0 < 1 + M.α * (M.ζ t * m₂ t)) :
    (∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => M.ζ s * m₂ s)
      (M.ζ M.T / M.σ ^ 2 * Real.exp (-(M.ζ t * m₂ t / (1 + M.ζ t * m₂ t)))
        * (1 + M.ζ t * m₂ t) ^ ((M.α - 2) / (M.α - 1))
        * (1 + M.α * (M.ζ t * m₂ t)) ^ (M.α / (M.α - 1))) (Icc 0 M.T) t) ∧
    (∀ t ∈ Icc 0 M.T, HasDerivWithinAt (fun s => -(M.ζ (M.T - s) * m₂ (M.T - s)))
      (M.ζ M.T / M.σ ^ 2 * ψ M (-(M.ζ (M.T - t) * m₂ (M.T - t)))) (Icc 0 M.T) t) ∧
    -(M.ζ (M.T - 0) * m₂ (M.T - 0)) = 0 :=
  AutoF.autonomous M m₂ m₃ h hα h1 h2
