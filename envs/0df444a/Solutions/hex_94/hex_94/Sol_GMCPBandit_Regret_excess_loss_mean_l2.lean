-- Prove2me | solution 1 for GMCPBandit.Regret.excess_loss_mean_l2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:57.587862+00:00
-- url     : https://prove2.me/submissions/d67707eb-6dc4-483f-b18e-34064836edf2

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Theorems.hex_23.hex_7c.Thm_GMCPBandit_Regret_glm_mean_sq_le_kl

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma exl_sfinite {ν : Measure ℝ} {g : ℝ → ℝ → ℝ} {Rmax : ℝ} (hglm : IsGLMFamily ν g Rmax) :
    SFinite ν := by
  set f : ℝ → ENNReal := fun r => ENNReal.ofReal (g r 0) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (hglm.measurable_g.comp (measurable_id.prodMk measurable_const))
  have hae : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
  have hne0 : ∀ᵐ r ∂ν, f r ≠ 0 := hae.mono fun r hr => by
    simp only [hf, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hglm.pos r hr 0
  have hneT : ∀ᵐ r ∂ν, f r ≠ ⊤ := Filter.Eventually.of_forall fun r => ENNReal.ofReal_ne_top
  have hfin : IsFiniteMeasure (ν.withDensity f) :=
    isFiniteMeasure_withDensity_ofReal (hglm.integrable 0).2
  have hsig : SigmaFinite ((ν.withDensity f).withDensity (fun r => (f r)⁻¹)) := by
    refine SigmaFinite.withDensity_of_ne_top ?_
    have : ∀ᵐ r ∂(ν.withDensity f), f r ≠ 0 := (withDensity_absolutelyContinuous ν f).ae_le hne0
    exact this.mono fun r hr => ENNReal.inv_ne_top.mpr hr
  rw [withDensity_inv_same hfm hne0 hneT] at hsig
  infer_instance

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d : ℕ} (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX]
    (𝒳 : Set (Fin d → ℝ)) (hPX : PX 𝒳ᶜ = 0) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (B σ : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ B → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (β0 β' : Fin d → ℝ) (hB : ∀ x ∈ 𝒳, |x ⬝ᵥ β0| ≤ B ∧ |x ⬝ᵥ β'| ≤ B) :
    ∫⁻ x, ENNReal.ofReal ((meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)) ^ 2) ∂PX ≤
      ENNReal.ofReal (4 * Rmax ^ 2 * ∫ x, (∫ r, (negLogDens g r (x ⬝ᵥ β') -
        negLogDens g r (x ⬝ᵥ β0)) * g r (x ⬝ᵥ β0) ∂ν) ∂PX) := by
  have := exl_sfinite hglm
  set I := Set.Icc (-Rmax) Rmax with hI
  have haeI : ∀ᵐ r ∂ν, r ∈ I := mem_ae_iff.mpr hglm.concentrated
  have hae𝒳 : ∀ᵐ x ∂PX, x ∈ 𝒳 := mem_ae_iff.mpr hPX
  set D : (Fin d → ℝ) → ℝ := fun x => ∫ r, (negLogDens g r (x ⬝ᵥ β') -
    negLogDens g r (x ⬝ᵥ β0)) * g r (x ⬝ᵥ β0) ∂ν with hD
  -- pointwise Pinsker
  have hpt : ∀ x ∈ 𝒳, (meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)) ^ 2 ≤ 4 * Rmax ^ 2 * D x := by
    intro x hx
    have h := glm_mean_sq_le_kl ν g Rmax hglm B σ hF (x ⬝ᵥ β0) (x ⬝ᵥ β') (hB x hx).1 (hB x hx).2
    rw [← neg_sub, neg_sq]; exact h
  have hD0 : ∀ x ∈ 𝒳, 0 ≤ D x := by
    intro x hx
    have h1 := hpt x hx
    have h2 : 0 < Rmax ^ 2 := by have := hglm.Rmax_pos; positivity
    nlinarith [sq_nonneg (meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0))]
  -- measurability of D
  have hFm : Measurable (fun p : (Fin d → ℝ) × ℝ => (negLogDens g p.2 (p.1 ⬝ᵥ β') -
      negLogDens g p.2 (p.1 ⬝ᵥ β0)) * g p.2 (p.1 ⬝ᵥ β0)) := by
    have h0 : Measurable (fun p : (Fin d → ℝ) × ℝ => g p.2 (p.1 ⬝ᵥ β0)) :=
      hglm.measurable_g.comp
        (measurable_snd.prodMk ((continuous_fst.dotProduct (continuous_const (y := β0))).measurable))
    have h1 : Measurable (fun p : (Fin d → ℝ) × ℝ => g p.2 (p.1 ⬝ᵥ β')) :=
      hglm.measurable_g.comp
        (measurable_snd.prodMk ((continuous_fst.dotProduct (continuous_const (y := β'))).measurable))
    unfold negLogDens
    exact ((h1.log.neg).sub (h0.log.neg)).mul h0
  have hDm : AEStronglyMeasurable D PX :=
    (hFm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
  -- boundedness of D on 𝒳
  have hDb : ∀ x ∈ 𝒳, |D x| ≤ |σ| * (2 * |B|) := by
    intro x hx
    set η := x ⬝ᵥ β0
    set η' := x ⬝ᵥ β'
    have hη := (hB x hx).1
    have hη' := (hB x hx).2
    have hlip : ∀ r ∈ I, |negLogDens g r η' - negLogDens g r η| ≤ σ * |η' - η| := by
      intro r hr
      have hs : Convex ℝ (Set.Icc (-B) B) := convex_Icc _ _
      have h := hs.norm_image_sub_le_of_norm_deriv_le (f := fun η => negLogDens g r η) (C := σ)
        (fun x _ => (hF r hr).1 x) (fun x hx => by
          simpa [Real.norm_eq_abs] using (hF r hr).2 x (abs_le.mpr hx))
        (abs_le.mp hη) (abs_le.mp hη')
      simpa [Real.norm_eq_abs] using h
    have hg := hglm.integrable η
    have hσ : σ * |η' - η| ≤ |σ| * (2 * |B|) := by
      have h1 : |η' - η| ≤ 2 * |B| := by
        have := abs_sub η' η
        have hB0 : |B| = B := abs_of_nonneg ((abs_nonneg _).trans hη)
        rw [hB0]; linarith
      calc σ * |η' - η| ≤ |σ| * |η' - η| := mul_le_mul_of_nonneg_right (le_abs_self σ) (abs_nonneg _)
        _ ≤ |σ| * (2 * |B|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    calc |D x| ≤ ∫ r, |(negLogDens g r η' - negLogDens g r η) * g r η| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ r, |σ| * (2 * |B|) * g r η ∂ν := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun r => abs_nonneg _)
            (hg.const_mul _) ?_
          filter_upwards [haeI] with r hr
          rw [abs_mul, abs_of_pos (hglm.pos r hr η)]
          exact mul_le_mul_of_nonneg_right ((hlip r hr).trans hσ) (hglm.pos r hr η).le
      _ = |σ| * (2 * |B|) := by rw [integral_const_mul, hglm.normalized η, mul_one]
  have hDi : Integrable D PX :=
    Integrable.of_bound hDm (|σ| * (2 * |B|)) (hae𝒳.mono fun x hx => by
      rw [Real.norm_eq_abs]; exact hDb x hx)
  calc ∫⁻ x, ENNReal.ofReal ((meanFn ν g (x ⬝ᵥ β') - meanFn ν g (x ⬝ᵥ β0)) ^ 2) ∂PX
      ≤ ∫⁻ x, ENNReal.ofReal (4 * Rmax ^ 2 * D x) ∂PX := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae𝒳] with x hx
        exact ENNReal.ofReal_le_ofReal (hpt x hx)
    _ = ENNReal.ofReal (∫ x, 4 * Rmax ^ 2 * D x ∂PX) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hDi.const_mul _)]
        filter_upwards [hae𝒳] with x hx
        have := hD0 x hx
        show (0 : ℝ) ≤ 4 * Rmax ^ 2 * D x
        positivity
    _ = ENNReal.ofReal (4 * Rmax ^ 2 * ∫ x, D x ∂PX) := by rw [integral_const_mul]

