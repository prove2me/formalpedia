-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_signed_secant_cash_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T08:22:08.18063+00:00
-- url     : https://prove2.me/submissions/fad1238d-804e-49f4-868b-99555cfb9020

import Mathlib
import Theorems.hex_0f.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_prepost
import Theorems.hex_e5.hex_18.Thm_AvramDividend_Classical_avram_locmoll_band_secant_integrable
import Theorems.hex_66.hex_34.Thm_AvramDividend_Classical_avram_locmoll_band_cash_real_discount_integral
import Theorems.hex_b9.hex_80.Thm_AvramDividend_Classical_avram_locmoll_band_dividend_secant_integral_exact
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_4e.hex_36.Thm_AvramDividend_Classical_avram_locmoll_band_secant_mean_value
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, ‖Diff ω + ∑' s : ℝ≥0, J ω s‖ ≤ K * Cash ω := by 
  intro Cash J Diff
  have hd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hd.norm : IsCompact ((fun z : ℝ => ‖deriv g z‖) '' Icc 0 R)).bddAbove
  refine ⟨1+max K 0,by positivity,?_⟩
  intro ω
  let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  let μ := (dividendMeasure D ω).restrict S
  let E : ℝ → ℝ := fun t => Real.exp (-(q*t))
  let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
  let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
  let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a-b)
  let F : ℝ → ℝ := fun t => E t * (1-Q (A t) (B t))
  have hband := avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω
  have hF : Integrable F μ := avram_locmoll_band_secant_integrable X x q D hD.1.1 ω (θ ω) g hg R hq.le hband
  obtain ⟨hE,hCash⟩ := avram_locmoll_band_cash_real_discount_integral X x q hq.le D hD.1.1 ω (θ ω)
  have hEq := avram_locmoll_band_dividend_secant_integral_exact X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss id tendsto_id ω
  change (∫ t, F t ∂μ) = Diff ω + ∑' s : ℝ≥0, J ω s at hEq
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  have hdom : ∀ᵐ t ∂μ, ‖F t‖ ≤ (1+max K 0)*E t := by
    filter_upwards [ae_restrict_mem hS] with t ht
    have ht0 : 0 ≤ t := ht.1.1
    have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0
    have hs : t.toNNReal ≤ θ ω := NNReal.coe_le_coe.mp (by rw [htc]; exact ht.2)
    have he : t.toNNReal = 0 ∨ (t.toNNReal : ℝ≥0∞) < ruinTime X x D ω := by
      rcases ht.1.2 with h | h
      · left; simp [h]
      · right; rwa [← ENNReal.ofReal_coe_nnreal,htc]
    obtain ⟨ha,hb⟩ := hband t.toNNReal hs he
    have hBA : B t ≤ A t := by
      have h := dividendStrategy_le_rightLimit D hD.1.1 ω t.toNNReal
      change x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω ≤ x + X.X t.toNNReal ω - D t.toNNReal ω
      linarith
    obtain ⟨z,hz,hzQ⟩ := avram_locmoll_band_secant_mean_value g hg (A t) (B t) hBA
    have hzR : z ∈ Icc 0 R := ⟨hb.1.trans hz.1,hz.2.trans ha.2⟩
    have hn : |deriv g z| ≤ max K 0 := (hK ⟨z,hzR,rfl⟩).trans (le_max_left _ _)
    change deriv g z = Q (A t) (B t) at hzQ
    change ‖E t * (1-Q (A t) (B t))‖ ≤ _
    rw [← hzQ,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm (1+max K 0)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hh := abs_sub_le (1 : ℝ) 0 (deriv g z)
    simp at hh
    linarith
  rw [← hEq]
  calc
    _ ≤ ∫ t, ‖F t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (1+max K 0)*E t ∂μ := integral_mono_ae hF.norm (hE.const_mul _) hdom
    _ = _ := by rw [integral_const_mul,hCash]
