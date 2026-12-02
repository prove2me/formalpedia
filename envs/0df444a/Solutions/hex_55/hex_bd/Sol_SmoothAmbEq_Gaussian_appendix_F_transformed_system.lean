-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_transformed_system
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:07:46.04881+00:00
-- url     : https://prove2.me/submissions/65677e3c-acac-47d9-bb9b-879b7a512312

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set
open SmoothAmbEq.Gaussian

namespace TransF

lemma den_pos (M : Model) {t : ℝ} (ht : 0 ≤ t) : 0 < M.σ ^ 2 + t * M.σ₀ ^ 2 := by
  have h1 := M.hσ; have h2 := M.hσ₀; positivity

lemma zeta_pos (M : Model) {t : ℝ} (ht : 0 ≤ t) : 0 < M.ζ t := by
  have h1 := M.hσ; have h2 := M.hσ₀; have := den_pos M ht
  unfold Model.ζ; positivity

lemma zeta_deriv (M : Model) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt M.ζ (-(M.ζ t) ^ 2 / M.σ ^ 2) t := by
  have hd := den_pos M ht
  have h := (hasDerivAt_const t (M.σ ^ 2 * M.σ₀ ^ 2)).div
    (((hasDerivAt_id t).mul_const (M.σ₀ ^ 2)).const_add (M.σ ^ 2)) hd.ne'
  have hfun : ((fun _ => M.σ ^ 2 * M.σ₀ ^ 2) / fun x => M.σ ^ 2 + id x * M.σ₀ ^ 2) = M.ζ := by
    funext s; rfl
  rw [hfun] at h
  refine h.congr_deriv ?_
  have h1 := M.hσ
  simp only [Model.ζ, id]
  field_simp
  ring

lemma zeta_inv_deriv (M : Model) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => (M.ζ s)⁻¹) (1 / M.σ ^ 2) t := by
  have h := (zeta_deriv M ht).inv (zeta_pos M ht).ne'
  refine h.congr_deriv ?_
  have := (zeta_pos M ht).ne'
  have := M.hσ
  field_simp

theorem transformed (M : Model) (m₂ m₃ : ℝ → ℝ) (h : SolvesODE516 M m₂ m₃) :
    (∀ t ∈ Icc 0 M.T,
      HasDerivWithinAt (fun s => M.ζ s * m₂ s)
        (M.ζ t * (M.ζ t * m₂ t + 1) * a₁ M t (m₂ t) (m₃ t) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt m₃ ((-2 * (M.ζ t * m₂ t) - (M.ζ t * m₂ t) ^ 2) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt (fun s => M.ζ s * m₂ s)
        ((1 + M.ζ t * m₂ t) ^ 2 * (1 + M.α * (M.ζ t * m₂ t))
          / ((M.ζ t)⁻¹ - M.α * m₃ t) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt (fun s => (M.ζ s)⁻¹ - M.α * m₃ s)
        ((1 + 2 * M.α * (M.ζ t * m₂ t) + M.α * (M.ζ t * m₂ t) ^ 2) / M.σ ^ 2) (Icc 0 M.T) t) ∧
    M.ζ M.T * m₂ M.T = 0 ∧ (M.ζ M.T)⁻¹ - M.α * m₃ M.T = (M.ζ M.T)⁻¹ := by
  obtain ⟨hpos, h2, h3, hT2, hT3⟩ := h
  refine ⟨fun t ht => ?_, by rw [hT2, mul_zero], by rw [hT3, mul_zero, sub_zero]⟩
  have hζ := zeta_pos M ht.1
  have hσ := M.hσ
  have hD := (hpos t ht).ne'
  have hzd := (zeta_deriv M ht.1).hasDerivWithinAt (s := Icc 0 M.T)
  have hzi := (zeta_inv_deriv M ht.1).hasDerivWithinAt (s := Icc 0 M.T)
  have hprod := hzd.mul (h2 t ht)
  have hF1 : HasDerivWithinAt (fun s => M.ζ s * m₂ s)
      (M.ζ t * (M.ζ t * m₂ t + 1) * a₁ M t (m₂ t) (m₃ t) / M.σ ^ 2) (Icc 0 M.T) t := by
    refine hprod.congr_deriv ?_
    field_simp
    ring
  refine ⟨hF1, ?_, ?_, ?_⟩
  · refine (h3 t ht).congr_deriv ?_
    ring
  · refine hF1.congr_deriv ?_
    simp only [a₁]
    field_simp
    ring
  · refine (hzi.sub ((h3 t ht).const_mul M.α)).congr_deriv ?_
    field_simp
    ring

end TransF

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (m₂ m₃ : ℝ → ℝ)
    (h : SolvesODE516 M m₂ m₃) :
    (∀ t ∈ Icc 0 M.T,
      HasDerivWithinAt (fun s => M.ζ s * m₂ s)
        (M.ζ t * (M.ζ t * m₂ t + 1) * a₁ M t (m₂ t) (m₃ t) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt m₃ ((-2 * (M.ζ t * m₂ t) - (M.ζ t * m₂ t) ^ 2) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt (fun s => M.ζ s * m₂ s)
        ((1 + M.ζ t * m₂ t) ^ 2 * (1 + M.α * (M.ζ t * m₂ t))
          / ((M.ζ t)⁻¹ - M.α * m₃ t) / M.σ ^ 2) (Icc 0 M.T) t ∧
      HasDerivWithinAt (fun s => (M.ζ s)⁻¹ - M.α * m₃ s)
        ((1 + 2 * M.α * (M.ζ t * m₂ t) + M.α * (M.ζ t * m₂ t) ^ 2) / M.σ ^ 2) (Icc 0 M.T) t) ∧
    M.ζ M.T * m₂ M.T = 0 ∧ (M.ζ M.T)⁻¹ - M.α * m₃ M.T = (M.ζ M.T)⁻¹ :=
  TransF.transformed M m₂ m₃ h
