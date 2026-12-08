-- Prove2me | solution 1 for BOLDSelect.Balance.gamma_pics_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:09:10.990262+00:00
-- url     : https://prove2.me/submissions/be38a9a8-8533-411b-b011-b8aec35e4a3f

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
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

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (k θ : Fin M → ℝ) (hk : ∀ x, 0 < k x) (hθ : ∀ x, 0 < θ x)
    (hF : ∀ x, F x = gammaMeasure (k x) (k x / θ x))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hbest : ∀ x, x ≠ xstar → θ x ≤ θ xstar)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x)))
    (u : Fin M → ℝ) (hu : ∀ x, 0 < u x)
    (hroot : ∀ x, x ≠ xstar → (α xstar * k xstar + α x * k x) / u x =
      α xstar * k xstar / θ xstar + α x * k x / θ x) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
          (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (α xstar * (k xstar * (u x / θ xstar - 1 - Real.log (u x / θ xstar))) +
          α x * (k x * (u x / θ x - 1 - Real.log (u x / θ x)))))) := by
  have hl0 : ∀ x, x ≠ xstar → 0 ≤ k x / θ x - k x / u x := by
    intro x hx
    have hinv : 1 / θ xstar ≤ 1 / θ x := one_div_le_one_div_of_le (hθ x) (hbest x hx)
    have hw : 0 < α xstar * k xstar + α x * k x := by
      have := mul_pos (hα xstar) (hk xstar); have := mul_pos (hα x) (hk x); linarith
    have e : (α xstar * k xstar + α x * k x) * (1 / u x) =
        α xstar * k xstar * (1 / θ xstar) + α x * k x * (1 / θ x) := by
      have h1 := hroot x hx
      rw [mul_one_div, h1]; ring
    have h1u : 1 / u x ≤ 1 / θ x := by
      have : (α xstar * k xstar + α x * k x) * (1 / u x) ≤
          (α xstar * k xstar + α x * k x) * (1 / θ x) := by
        rw [e]; nlinarith [mul_pos (hα xstar) (hk xstar)]
      exact le_of_mul_le_mul_left this hw
    have : k x / u x ≤ k x / θ x := by
      rw [div_eq_mul_one_div (k x) (u x), div_eq_mul_one_div (k x) (θ x)]
      exact mul_le_mul_of_nonneg_left h1u (hk x).le
    linarith
  have hr : ∀ x, 0 < k x / θ x := fun x => div_pos (hk x) (hθ x)
  have h := pics_rate_general P F W hW xstar hne
    (fun x => by rw [hF x]; exact gx_nd _ _ (hk x) (hr x)) N α hα hN
    (fun x => k xstar / θ xstar - k xstar / u x) (fun x => k x / θ x - k x / u x) u
    (fun x _ => by
      rw [hF xstar]
      exact gx_mem_interior _ _ _ (hk xstar) (hr xstar)
        (by have := div_pos (hk xstar) (hu x); linarith))
    (fun x _ => by
      rw [hF x]
      exact gx_mem_interior _ _ _ (hk x) (hr x) (by have := div_pos (hk x) (hu x); linarith))
    (fun x _ => by rw [hF xstar]; exact gx_tilt_mean _ _ _ (hk xstar) (hθ xstar) (hu x))
    (fun x _ => by rw [hF x]; exact gx_tilt_mean _ _ _ (hk x) (hθ x) (hu x))
    (fun x hx => by
      have : α xstar * (k xstar / θ xstar - k xstar / u x) + α x * (k x / θ x - k x / u x) =
          (α xstar * k xstar / θ xstar + α x * k x / θ x) -
            (α xstar * k xstar + α x * k x) / u x := by ring
      rw [this, hroot x hx]; ring) hl0
  convert h using 3
  funext x
  rw [hF xstar, hF x, gx_legendre _ _ _ (hk xstar) (hθ xstar) (hu x),
    gx_legendre _ _ _ (hk x) (hθ x) (hu x)]


