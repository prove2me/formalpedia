-- Prove2me | solution 1 for BOLDSelect.Balance.rateI_exponential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:51:13.3295+00:00
-- url     : https://prove2.me/submissions/782159f6-96ce-423b-ba06-94a14da1e301

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- the moment generating integral of the exponential law with rate `r` -/
lemma exp_lintegral (r γ : ℝ) (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(expMeasure r) =
      ∫⁻ x in Ici 0, ENNReal.ofReal (r * Real.exp ((γ - r) * x)) := by
  unfold expMeasure gammaMeasure
  have hm : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  rw [← lintegral_indicator measurableSet_Ici]
  congr 1
  funext x
  simp only [Pi.mul_apply, indicator]
  have : gammaPDF 1 r x = exponentialPDF r x := rfl
  rw [this, exponentialPDF_eq]
  by_cases h : 0 ≤ x
  · have h' : x ∈ Ici (0:ℝ) := h
    rw [if_pos h, if_pos h', ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 2; ring_nf
  · have h' : x ∉ Ici (0:ℝ) := h
    rw [if_neg h, if_neg h']; simp

lemma exp_lintegral_lt (r γ : ℝ) (hr : 0 < r) (hγ : γ < r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(expMeasure r) = ENNReal.ofReal (r / (r - γ)) := by
  rw [exp_lintegral r γ hr]
  have hint : IntegrableOn (fun x => r * Real.exp ((γ - r) * x)) (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul r
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun x => by positivity))]
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  have : r - γ ≠ 0 := by linarith
  have : γ - r ≠ 0 := by linarith
  rw [neg_div]
  have e : -(1 / (γ - r)) = 1 / (r - γ) := by rw [← one_div_neg_eq_neg_one_div]; congr 1; ring
  rw [e, mul_one_div]

lemma exp_lintegral_ge (r γ : ℝ) (hr : 0 < r) (hγ : r ≤ γ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂(expMeasure r) = ⊤ := by
  rw [exp_lintegral r γ hr, eq_top_iff]
  calc (⊤ : ℝ≥0∞) = ∫⁻ x in Ici (0:ℝ), ENNReal.ofReal r := by
        rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top (by simpa using hr)]
    _ ≤ ∫⁻ x in Ici 0, ENNReal.ofReal (r * Real.exp ((γ - r) * x)) := by
        refine setLIntegral_mono (by fun_prop) (fun x hx => ?_)
        apply ENNReal.ofReal_le_ofReal
        have : 1 ≤ Real.exp ((γ - r) * x) := Real.one_le_exp (mul_nonneg (by linarith) hx)
        nlinarith

lemma exp_logMGF (r γ : ℝ) (hr : 0 < r) :
    BellWilliams2001.ThresholdPolicy.logMGF (expMeasure r) id γ =
      if γ < r then ((Real.log (r / (r - γ)) : ℝ) : EReal) else ⊤ := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  simp only [id]
  split_ifs with h
  · rw [exp_lintegral_lt r γ hr h, ENNReal.log_ofReal_of_pos (div_pos hr (by linarith))]
  · rw [exp_lintegral_ge r γ hr (not_lt.1 h), ENNReal.log_top]

lemma exp_sup_pos (r u : ℝ) (hr : 0 < r) (hu : 0 < u) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (expMeasure r) id γ) =
      ((u * r - 1 - Real.log (u * r) : ℝ) : EReal) := by
  apply le_antisymm
  · refine iSup_le fun γ => ?_
    rw [exp_logMGF r γ hr]
    split_ifs with h
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have ht : 0 < (r - γ) * u := mul_pos (by linarith) hu
      have e : Real.log (r / (r - γ)) = Real.log (u * r) - Real.log ((r - γ) * u) := by
        rw [← Real.log_div (by positivity) ht.ne']
        congr 1; field_simp
      rw [e]
      have := Real.log_le_sub_one_of_pos ht
      nlinarith
    · simp
  · refine le_trans (le_of_eq ?_) (le_iSup _ (r - 1 / u))
    rw [exp_logMGF r _ hr, if_pos (by have := one_div_pos.2 hu; linarith), ← EReal.coe_sub]
    congr 1
    have e : r / (r - (r - 1 / u)) = u * r := by field_simp; ring
    rw [e]
    field_simp

lemma exp_sup_nonpos (r u : ℝ) (hr : 0 < r) (hu : u ≤ 0) :
    (⨆ γ : ℝ, ((γ * u : ℝ) : EReal) - BellWilliams2001.ThresholdPolicy.logMGF (expMeasure r) id γ) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  set γ := r - r * Real.exp (|y| + 1) with hγ
  have he : 1 ≤ Real.exp (|y| + 1) := Real.one_le_exp (by positivity)
  have hγ0 : γ ≤ 0 := by rw [hγ]; nlinarith
  have hγr : γ < r := by rw [hγ]; have := Real.exp_pos (|y| + 1); nlinarith
  refine lt_of_lt_of_le ?_ (le_iSup _ γ)
  rw [exp_logMGF r γ hr, if_pos hγr, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have e : r / (r - γ) = Real.exp (-(|y| + 1)) := by
    rw [hγ, Real.exp_neg]; field_simp; ring
  rw [e, Real.log_exp]
  have : 0 ≤ γ * u := mul_nonneg_of_nonpos_of_nonpos hγ0 hu
  have := le_abs_self y
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ = if 0 < u then ((u / θ - 1 - Real.log (u / θ) : ℝ) : EReal) else ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre
  rw [hFam, if_pos hθ]
  split_ifs with hu
  · rw [exp_sup_pos θ⁻¹ u (inv_pos.2 hθ) hu, div_eq_mul_inv]
  · exact exp_sup_nonpos θ⁻¹ u (inv_pos.2 hθ) (not_lt.1 hu)
