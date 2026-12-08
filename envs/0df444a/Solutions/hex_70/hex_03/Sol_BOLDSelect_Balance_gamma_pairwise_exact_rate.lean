-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_pairwise_exact_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:45:44.829466+00:00
-- url     : https://prove2.me/submissions/8f5778ab-4310-404b-ad76-a12b417f9dd6

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma gx_tilt (k r γ x : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : γ < r) :
    gammaPDF k r x * ENNReal.ofReal (Real.exp (γ * x)) =
      ENNReal.ofReal ((r / (r - γ)) ^ k) * gammaPDF k (r - γ) x := by
  have hrg : 0 < r - γ := by linarith
  by_cases hx : 0 ≤ x
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow hr.le hrg.le]
    have hΓ := (Real.Gamma_pos_of_pos hk).ne'
    have h1 := (Real.rpow_pos_of_pos hrg k).ne'
    have e : Real.exp (-(r * x)) * Real.exp (x * γ) = Real.exp (-(x * (r - γ))) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp
    rw [mul_assoc, e]
  · rw [gammaPDF_of_neg (not_le.1 hx), gammaPDF_of_neg (not_le.1 hx)]; simp

lemma gx_lintegral_lt (k r γ : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : γ < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(gammaMeasure k r) =
      ENNReal.ofReal ((r / (r - γ)) ^ k) := by
  unfold gammaMeasure
  have hm : Measurable (gammaPDF k r) := (measurable_gammaPDFReal k r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  simp only [Pi.mul_apply]
  simp_rw [gx_tilt k r γ _ hk hr hγ]
  have hm2 : Measurable (gammaPDF k (r - γ)) := (measurable_gammaPDFReal k (r - γ)).ennreal_ofReal
  rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one hk (by linarith), mul_one]

lemma gx_int (k r γ : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : γ < r) :
    Integrable (fun w => Real.exp (γ * id w)) (gammaMeasure k r) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[gammaMeasure k r] fun t => Real.exp (γ * id t) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  simp only [id]
  rw [gx_lintegral_lt k r γ hk hr hγ]; exact ENNReal.ofReal_lt_top

lemma gx_mem_interior (k r l : ℝ) (hk : 0 < k) (hr : 0 < r) (hl : l < r) :
    l ∈ interior (integrableExpSet id (gammaMeasure k r)) := by
  have hsub : Iio r ⊆ integrableExpSet id (gammaMeasure k r) := fun γ hγ => gx_int k r γ hk hr hγ
  have := interior_mono hsub
  rw [isOpen_Iio.interior_eq] at this
  exact this hl

lemma gx_cgf (k r γ : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : γ < r) :
    cgf id (gammaMeasure k r) γ = k * Real.log (r / (r - γ)) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[gammaMeasure k r] fun t => Real.exp (γ * id t) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (gx_int k r γ hk hr hγ) hnn
  simp only [id] at h
  rw [gx_lintegral_lt k r γ hk hr hγ] at h
  have hp : 0 < r / (r - γ) := div_pos hr (by linarith)
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (Real.exp_pos _).le)
    (Real.rpow_pos_of_pos hp k).le).mp h
  simp only [cgf, mgf, id]
  rw [h2, Real.log_rpow hp]

lemma gx_deriv (k r l : ℝ) (hk : 0 < k) (hr : 0 < r) (hl : l < r) :
    deriv (cgf id (gammaMeasure k r)) l = k / (r - l) := by
  have hev : cgf id (gammaMeasure k r) =ᶠ[𝓝 l] fun γ => k * Real.log (r / (r - γ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hl] with γ hγ
    exact gx_cgf k r γ hk hr hγ
  rw [hev.deriv_eq]
  have hrl : r - l ≠ 0 := by linarith
  have h1 : HasDerivAt (fun γ => r - γ) (-1) l := by
    simpa using (hasDerivAt_id l).const_sub r
  have h2 : HasDerivAt (fun γ => r / (r - γ)) ((0 * (r - l) - r * -1) / (r - l) ^ 2) l :=
    (hasDerivAt_const l r).div h1 hrl
  have h3 := (h2.log (div_pos hr (by linarith)).ne').const_mul k
  rw [h3.deriv]
  field_simp
  ring

lemma gx_nd (k r : ℝ) (hk : 0 < k) (hr : 0 < r) (c : ℝ) : gammaMeasure k r {c}ᶜ ≠ 0 := by
  have : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  have hc : gammaMeasure k r {c} = 0 := by
    unfold gammaMeasure
    exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)
  rw [measure_compl (measurableSet_singleton c) (measure_ne_top _ _), hc, measure_univ]
  simp

lemma gx_tilt_mean (k θ u : ℝ) (hk : 0 < k) (hθ : 0 < θ) (hu : 0 < u) :
    deriv (cgf id (gammaMeasure k (k / θ))) (k / θ - k / u) = u := by
  rw [gx_deriv k (k / θ) _ hk (div_pos hk hθ) (by have := div_pos hk hu; linarith)]
  have : k / θ - (k / θ - k / u) = k / u := by ring
  rw [this]; field_simp

lemma gx_legendre (k θ u : ℝ) (hk : 0 < k) (hθ : 0 < θ) (hu : 0 < u) :
    (BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF (gammaMeasure k (k / θ)) id) u).toReal =
      k * (u / θ - 1 - Real.log (u / θ)) := by
  let Fam : Fin 1 → ℝ → Measure ℝ := fun _ θ =>
    if 0 < θ then gammaMeasure k (k / θ) else Measure.dirac θ
  have h := rateI_gamma Fam (fun _ => k) (fun _ => hk) (fun _ _ => rfl) 0 u θ hθ
  rw [if_pos hu] at h
  have hF : Fam 0 θ = gammaMeasure k (k / θ) := by simp only [Fam, if_pos hθ]
  unfold rateI at h
  rw [hF] at h
  rw [h, EReal.toReal_coe]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (k₁ k₂ θ₁ θ₂ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hθ₂ : 0 < θ₂) (hθ : θ₂ ≤ θ₁)
    (hFx : F x = gammaMeasure k₁ (k₁ / θ₁)) (hFy : F y = gammaMeasure k₂ (k₂ / θ₂))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (u : ℝ) (hu : 0 < u)
    (hroot : (α₁ * k₁ + α₂ * k₂) / u = α₁ * k₁ / θ₁ + α₂ * k₂ / θ₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (k₁ * (u / θ₁ - 1 - Real.log (u / θ₁))) +
          α₂ * (k₂ * (u / θ₂ - 1 - Real.log (u / θ₂))) + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (k₁ * (u / θ₁ - 1 - Real.log (u / θ₁))) +
          α₂ * (k₂ * (u / θ₂ - 1 - Real.log (u / θ₂))) - η)))) := by
  have hθ₁ : 0 < θ₁ := lt_of_lt_of_le hθ₂ hθ
  have hbal : α₁ * (k₁ / θ₁ - k₁ / u) + α₂ * (k₂ / θ₂ - k₂ / u) = 0 := by
    have : α₁ * (k₁ / θ₁ - k₁ / u) + α₂ * (k₂ / θ₂ - k₂ / u) =
        (α₁ * k₁ / θ₁ + α₂ * k₂ / θ₂) - (α₁ * k₁ + α₂ * k₂) / u := by ring
    rw [this, hroot]; ring
  have hl₂0 : 0 ≤ k₂ / θ₂ - k₂ / u := by
    -- 1/u is a weighted average of 1/θ₁ ≤ 1/θ₂, hence 1/u ≤ 1/θ₂
    have hinv : 1 / θ₁ ≤ 1 / θ₂ := one_div_le_one_div_of_le hθ₂ hθ
    have hw : 0 < α₁ * k₁ + α₂ * k₂ := by positivity
    have e : (α₁ * k₁ + α₂ * k₂) * (1 / u) = α₁ * k₁ * (1 / θ₁) + α₂ * k₂ * (1 / θ₂) := by
      have := hroot; field_simp at this ⊢; linarith
    have h1u : 1 / u ≤ 1 / θ₂ := by
      have : (α₁ * k₁ + α₂ * k₂) * (1 / u) ≤ (α₁ * k₁ + α₂ * k₂) * (1 / θ₂) := by
        rw [e]; nlinarith [mul_pos hα₁ hk₁]
      exact le_of_mul_le_mul_left this hw
    have : k₂ / u ≤ k₂ / θ₂ := by
      rw [div_eq_mul_one_div k₂ u, div_eq_mul_one_div k₂ θ₂]
      exact mul_le_mul_of_nonneg_left h1u hk₂.le
    linarith
  have hr₁ : 0 < k₁ / θ₁ := div_pos hk₁ hθ₁
  have hr₂ : 0 < k₂ / θ₂ := div_pos hk₂ hθ₂
  have h := pairwise_exact_rate_legendre P F W hW x y hxy
    (by rw [hFx]; exact gx_nd _ _ hk₁ hr₁) (by rw [hFy]; exact gx_nd _ _ hk₂ hr₂)
    (k₁ / θ₁ - k₁ / u) (k₂ / θ₂ - k₂ / u) u
    (by rw [hFx]; exact gx_mem_interior _ _ _ hk₁ hr₁ (by have := div_pos hk₁ hu; linarith))
    (by rw [hFy]; exact gx_mem_interior _ _ _ hk₂ hr₂ (by have := div_pos hk₂ hu; linarith))
    (by rw [hFx]; exact gx_tilt_mean k₁ θ₁ u hk₁ hθ₁ hu)
    (by rw [hFy]; exact gx_tilt_mean k₂ θ₂ u hk₂ hθ₂ hu)
    α₁ α₂ hα₁ hα₂ hbal hl₂0 m₁ m₂ hm₁ hm₂ η hη
  rw [hFx, hFy, gx_legendre k₁ θ₁ u hk₁ hθ₁ hu, gx_legendre k₂ θ₂ u hk₂ hθ₂ hu] at h
  exact h


