-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_E_pi_hat_eq_pi_star
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:04:57.978454+00:00
-- url     : https://prove2.me/submissions/7d2b210e-5791-48c4-90ae-8bb96fc0a0c3

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_ce.hex_45.Thm_SmoothAmbEq_Gaussian_lemma_C_2
import Theorems.hex_e3.hex_d0.Thm_SmoothAmbEq_Gaussian_appendix_E_tilted_mean

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open SmoothAmbEq.Gaussian

namespace PiHat

lemma zeta_pos' (M : Model) {t : ℝ} (ht : 0 ≤ t) : 0 < M.ζ t := by
  have h1 := M.hσ; have h2 := M.hσ₀
  unfold Model.ζ; positivity

theorem pi_hat (M : Model) (c : Coeffs) (t x β : ℝ) (ht : 0 ≤ t)
    (hpos : 0 < (M.ζ t)⁻¹ - M.α * c.m₃ t)
    (hm4 : c.m₄ t = -M.r * c.m₁ t - M.r * c.m₂ t)
    (hm5 : c.m₅ t = -M.r * c.m₂ t - M.r * c.m₃ t) :
    Real.exp (-M.r * (M.T - t)) / (M.k * M.σ ^ 2) *
      ((β - M.r)
        + ((∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
            / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)) - β)
        + M.ζ t * (∫ z, Real.exp (M.α * fz c z t β) * (c.m₁ t * β + c.m₂ t * z + c.m₄ t)
              ∂(gaussianReal β (M.ζ t).toNNReal))
            / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)))
      = piStar M c t x β := by
  have hζ := zeta_pos' M ht
  have hR := (appendix_E_tilted_mean M c t β ht hpos).1
  set N := gaussianReal β (M.ζ t).toNNReal with hN
  set ζ := M.ζ t with hζdef
  set v : ℝ≥0 := ζ.toNNReal with hv
  have hvr : (v : ℝ) = ζ := Real.coe_toNNReal _ hζ.le
  set a := 1 / 2 * (M.α * c.m₃ t) with ha
  set b := M.α * (c.m₂ t * β + c.m₅ t) with hb
  set K := M.α * (1 / 2 * c.m₁ t * β ^ 2 + c.m₄ t * β + c.m₆ t) with hK
  have hsplit : ∀ z, Real.exp (M.α * fz c z t β) = Real.exp K * Real.exp (a * z ^ 2 + b * z) := by
    intro z; rw [← Real.exp_add]; congr 1; simp only [fz, ha, hb, hK]; ring
  have h2av : 2 * a * (v : ℝ) < 1 := by
    rw [hvr, ha]
    have : ζ * (ζ⁻¹ - M.α * c.m₃ t) > 0 := mul_pos hζ hpos
    have e : ζ * (ζ⁻¹ - M.α * c.m₃ t) = 1 - M.α * c.m₃ t * ζ := by field_simp
    nlinarith
  obtain ⟨hL, hI, -⟩ := (lemma_C_2 β a b v).1 h2av
  have hq0 : 0 < 1 - 2 * a * (v : ℝ) := by linarith
  have hmeas : AEStronglyMeasurable (fun z => Real.exp (a * z ^ 2 + b * z)) N := by fun_prop
  have hint0 : Integrable (fun z => Real.exp (a * z ^ 2 + b * z)) N :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))).mp (by rw [hL]; exact ENNReal.ofReal_ne_top)
  have hpos0 : 0 < ∫ z, Real.exp (a * z ^ 2 + b * z) ∂N := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
      hmeas, hL, ENNReal.toReal_ofReal (by positivity)]
    have := Real.sqrt_pos.mpr hq0
    positivity
  have hE : (fun z => Real.exp (M.α * fz c z t β)) = fun z => Real.exp K * Real.exp (a * z ^ 2 + b * z) :=
    funext hsplit
  have hI0int : Integrable (fun z => Real.exp (M.α * fz c z t β)) N := by
    rw [hE]; exact hint0.const_mul _
  have hI1int : Integrable (fun z => z * Real.exp (M.α * fz c z t β)) N := by
    have : (fun z => z * Real.exp (M.α * fz c z t β))
        = fun z => Real.exp K * (z * Real.exp (a * z ^ 2 + b * z)) := by
      funext z; rw [hsplit]; ring
    rw [this]; exact hI.const_mul _
  set I0 := ∫ z, Real.exp (M.α * fz c z t β) ∂N with hI0
  set I1 := ∫ z, z * Real.exp (M.α * fz c z t β) ∂N with hI1
  have hI0pos : 0 < I0 := by
    rw [hI0, hE, integral_const_mul]; exact mul_pos (Real.exp_pos _) hpos0
  have hlin : ∫ z, Real.exp (M.α * fz c z t β) * (c.m₁ t * β + c.m₂ t * z + c.m₄ t) ∂N
      = c.m₂ t * I1 + (c.m₁ t * β + c.m₄ t) * I0 := by
    have : (fun z => Real.exp (M.α * fz c z t β) * (c.m₁ t * β + c.m₂ t * z + c.m₄ t))
        = fun z => c.m₂ t * (z * Real.exp (M.α * fz c z t β))
            + (c.m₁ t * β + c.m₄ t) * Real.exp (M.α * fz c z t β) := by
      funext z; ring
    rw [this, integral_add (hI1int.const_mul _) (hI0int.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [hlin]
  have hR' : I1 = (ζ⁻¹ * β + M.α * c.m₂ t * β + M.α * c.m₅ t) / (ζ⁻¹ - M.α * c.m₃ t) * I0 := by
    rw [← hR]; field_simp
  rw [hR']
  simp only [piStar, a₁]
  rw [← hζdef, hm4, hm5] at *
  have hk := M.hk; have hσ := M.hσ
  have hD := hpos.ne'
  have hζ0 := hζ.ne'
  have hD' : 1 - ζ * M.α * c.m₃ t ≠ 0 := by
    have e : ζ * (ζ⁻¹ - M.α * c.m₃ t) = 1 - ζ * M.α * c.m₃ t := by field_simp
    rw [← e]; exact (mul_pos hζ hpos).ne'
  field_simp
  ring

end PiHat

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (c : Coeffs) (t x β : ℝ) (ht : 0 ≤ t)
    (hpos : 0 < (M.ζ t)⁻¹ - M.α * c.m₃ t)
    (hm4 : c.m₄ t = -M.r * c.m₁ t - M.r * c.m₂ t)
    (hm5 : c.m₅ t = -M.r * c.m₂ t - M.r * c.m₃ t) :
    Real.exp (-M.r * (M.T - t)) / (M.k * M.σ ^ 2) *
      ((β - M.r)
        + ((∫ z, z * Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal))
            / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)) - β)
        + M.ζ t * (∫ z, Real.exp (M.α * fz c z t β) * (c.m₁ t * β + c.m₂ t * z + c.m₄ t)
              ∂(gaussianReal β (M.ζ t).toNNReal))
            / (∫ z, Real.exp (M.α * fz c z t β) ∂(gaussianReal β (M.ζ t).toNNReal)))
      = piStar M c t x β :=
  PiHat.pi_hat M c t x β ht hpos hm4 hm5
