-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:17:14.829358+00:00
-- url     : https://prove2.me/submissions/d6cbde69-7eda-4f74-9a08-a202c794daef

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- exponential tilting of a gamma density -/
lemma gam_tilt (k r γ x : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : γ < r) :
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

lemma gam_lintegral_lt (k r γ : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : γ < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(gammaMeasure k r) =
      ENNReal.ofReal ((r / (r - γ)) ^ k) := by
  unfold gammaMeasure
  have hm : Measurable (gammaPDF k r) := (measurable_gammaPDFReal k r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  simp only [Pi.mul_apply]
  simp_rw [gam_tilt k r γ _ hk hr hγ]
  have hm2 : Measurable (gammaPDF k (r - γ)) := (measurable_gammaPDFReal k (r - γ)).ennreal_ofReal
  rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one hk (by linarith), mul_one]

lemma gam_lintegral_mono (k r γ γ' : ℝ) (h : γ' ≤ γ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ' * x)) ∂(gammaMeasure k r) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(gammaMeasure k r) := by
  unfold gammaMeasure
  have hm : Measurable (gammaPDF k r) := (measurable_gammaPDFReal k r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  refine lintegral_mono fun x => ?_
  simp only [Pi.mul_apply]
  by_cases hx : 0 ≤ x
  · gcongr
  · rw [gammaPDF_of_neg (not_le.1 hx)]; simp

lemma gam_lintegral_ge (k r γ : ℝ) (hk : 0 < k) (hr : 0 < r) (hγ : r ≤ γ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(gammaMeasure k r) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun B => ?_
  set c : ℝ := Real.log ((B : ℝ) + 1) / k + 1 with hc
  set γ' := r - r * Real.exp (-c) with hγ'
  have hB : (0 : ℝ) ≤ B := B.2
  have hc0 : 0 < c := by
    have : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [hc]; positivity
  have hle1 : Real.exp (-c) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have he : 0 < Real.exp (-c) := Real.exp_pos _
  have hγ'r : γ' < r := by rw [hγ']; nlinarith
  have hγ'γ : γ' ≤ γ := by rw [hγ']; nlinarith
  have hval : (r / (r - γ')) ^ k = Real.exp (c * k) := by
    have : r / (r - γ') = Real.exp c := by
      rw [hγ', Real.exp_neg]
      have := Real.exp_pos c
      field_simp
      ring
    rw [this, ← Real.exp_mul]
  have hbig : (B : ℝ) ≤ Real.exp (c * k) := by
    have : c * k = Real.log ((B : ℝ) + 1) + k := by rw [hc]; field_simp
    rw [this, Real.exp_add, Real.exp_log (by linarith)]
    have := Real.one_le_exp hk.le
    nlinarith
  calc (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := by simp
    _ ≤ ENNReal.ofReal ((r / (r - γ')) ^ k) := ENNReal.ofReal_le_ofReal (by rw [hval]; exact hbig)
    _ = _ := (gam_lintegral_lt k r γ' hk hr hγ'r).symm
    _ ≤ _ := gam_lintegral_mono k r γ γ' hγ'γ

lemma gam_logMGF (k r γ : ℝ) (hk : 0 < k) (hr : 0 < r) :
    BellWilliams2001.ThresholdPolicy.logMGF (gammaMeasure k r) id γ =
      if γ < r then ((k * Real.log (r / (r - γ)) : ℝ) : EReal) else ⊤ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  simp only [id]
  split_ifs with h
  · have hp : 0 < r / (r - γ) := div_pos hr (by linarith)
    rw [gam_lintegral_lt k r γ hk hr h, ENNReal.log_ofReal_of_pos (Real.rpow_pos_of_pos hp k),
      Real.log_rpow hp]
  · rw [gam_lintegral_ge k r γ hk hr (not_lt.1 h), ENNReal.log_top]

lemma gam_sup_pos (k r u : ℝ) (hk : 0 < k) (hr : 0 < r) (hu : 0 < u) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF (gammaMeasure k r) id γ) =
      ((u * r - k - k * Real.log (u * r / k) : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun γ => ?_
    rw [gam_logMGF k r γ hk hr]
    split_ifs with h
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hrg : 0 < r - γ := by linarith
      have ht : 0 < (r - γ) * u / k := by positivity
      have e : Real.log (r / (r - γ)) = Real.log (u * r / k) - Real.log ((r - γ) * u / k) := by
        rw [← Real.log_div (by positivity) ht.ne']
        congr 1
        have : r - γ ≠ 0 := by linarith
        field_simp
      rw [e]
      have hl := Real.log_le_sub_one_of_pos ht
      have e2 : k * ((r - γ) * u / k) = (r - γ) * u := by field_simp
      nlinarith
    · simp
  · refine le_trans (le_of_eq ?_) (le_iSup _ (r - k / u))
    have hku : 0 < k / u := div_pos hk hu
    rw [gam_logMGF k r _ hk hr, if_pos (by linarith), ← EReal.coe_sub]
    congr 1
    have e : r / (r - (r - k / u)) = u * r / k := by
      have : r - (r - k / u) = k / u := by ring
      rw [this]; field_simp
    rw [e]
    field_simp

lemma gam_sup_nonpos (k r u : ℝ) (hk : 0 < k) (hr : 0 < r) (hu : u ≤ 0) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) -
        BellWilliams2001.ThresholdPolicy.logMGF (gammaMeasure k r) id γ) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set c := (|y| + 1) / k with hc
  set γ := r - r * Real.exp c with hγ
  have hc0 : 0 < c := by rw [hc]; positivity
  have he : 1 ≤ Real.exp c := Real.one_le_exp hc0.le
  have hγ0 : γ ≤ 0 := by rw [hγ]; nlinarith
  have hγr : γ < r := by rw [hγ]; have := Real.exp_pos c; nlinarith
  refine lt_of_lt_of_le ?_ (le_iSup _ γ)
  rw [gam_logMGF k r γ hk hr, if_pos hγr, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have e : r / (r - γ) = Real.exp (-c) := by
    rw [hγ, Real.exp_neg]; have := Real.exp_pos c; field_simp; ring
  rw [e, Real.log_exp]
  have e2 : k * -c = -(|y| + 1) := by rw [hc]; field_simp
  rw [e2]
  have : 0 ≤ γ * u := mul_nonneg_of_nonpos_of_nonpos hγ0 hu
  have := le_abs_self y
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ =
      if 0 < u then ((k x * (u / θ - 1 - Real.log (u / θ)) : ℝ) : EReal) else ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  rw [hFam, if_pos hθ]
  have hr : 0 < k x / θ := div_pos (hk x) hθ
  split_ifs with hu
  · rw [gam_sup_pos (k x) (k x / θ) u (hk x) hr hu]
    congr 1
    have e1 : u * (k x / θ) / k x = u / θ := by have := (hk x).ne'; field_simp
    rw [e1]
    have e2 : u * (k x / θ) = k x * (u / θ) := by ring
    rw [e2]; ring
  · exact gam_sup_nonpos (k x) (k x / θ) u (hk x) hr (not_lt.1 hu)
