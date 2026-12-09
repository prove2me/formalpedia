-- Prove2me | solution 1 for Helfgott.norm_fourier_etaU_le_first_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T23:41:13.026166+00:00
-- url     : https://prove2.me/submissions/7025dcc4-d096-4c56-8494-125114de305e

import Mathlib
import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Definitions.hex_48.hex_e5.Def_TaoFivePrimes_RepresentationCount
import Definitions.hex_30.hex_ef.Def_TaoFivePrimes_SmoothedExpSum
import Theorems.hex_73.hex_bf.Thm_TaoFivePrimes_eta0_fourier_decay_variation_source

open MeasureTheory Filter FourierTransform
open scoped BigOperators Classical Topology FourierTransform

namespace Helfgott

theorem eta2_nonneg (r : ℝ) : 0 ≤ etaTwo r := by
  unfold etaTwo; split_ifs <;> positivity

theorem eta2_le (r : ℝ) : etaTwo r ≤ 3 := by
  unfold etaTwo
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

theorem eta2_eq_zero {r : ℝ} (h : r ∉ Set.Ioo (1/4 : ℝ) 1) : etaTwo r = 0 := by
  unfold etaTwo
  split_ifs with hr
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rw [max_eq_right, mul_zero]
    rw [sub_nonpos]
    rcases h with h | h
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      have : Real.log (2 * r) ≤ Real.log (1/2) := Real.log_le_log (by positivity) (by linarith)
      rw [one_div, Real.log_inv] at this
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by norm_num) (by linarith)
  · rfl

theorem eta0_eq_etaTwo : TaoFivePrimes.eta0 = etaTwo := by
  funext r
  unfold TaoFivePrimes.eta0 etaTwo
  congr 2
  exact max_comm _ _

theorem eta2_measurable : Measurable etaTwo := by
  unfold etaTwo
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · fun_prop
  · exact measurable_const

theorem phi_measurable : Measurable phi := by
  unfold phi
  fun_prop

/-- `∫_0^∞ w e^{-w²/2} dw = 1`. -/
theorem integral_w_exp_neg_sq_half :
    ∫ w in Set.Ioi (0:ℝ), w * Real.exp (-(1/2) * w ^ 2) = 1 := by
  have hderiv : ∀ x ∈ Set.Ici (0:ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-(1/2) * x ^ 2))
        (x * Real.exp (-(1/2) * x ^ 2)) x := by
    intro x _
    have hbase : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h1 : HasDerivAt (fun x : ℝ => -(1/2 : ℝ) * x ^ 2) (-x) x := by
      have := hbase.const_mul (-(1/2 : ℝ))
      have hd : -(1/2 : ℝ) * (2 * x) = -x := by ring
      rw [hd] at this
      exact this
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(1/2) * x ^ 2))
        (Real.exp (-(1/2) * x ^ 2) * (-x)) x := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-(1/2) * x ^ 2))
        (-(Real.exp (-(1/2) * x ^ 2) * (-x))) x := h2.neg
    have hd3 : -(Real.exp (-(1/2) * x ^ 2) * (-x)) = x * Real.exp (-(1/2) * x ^ 2) := by ring
    rw [hd3] at h3
    exact h3
  have hint : IntegrableOn (fun x : ℝ => x * Real.exp (-(1/2) * x ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)).integrableOn
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-(1/2) * x ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-(1/2) * x ^ 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have hc : Tendsto (fun x : ℝ => -(1/2 : ℝ) * x ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (f := fun x : ℝ => x ^ 2) (l := atTop)
          (r := -(1/2)) (show -(1/2 : ℝ) < 0 by norm_num) hpow
      exact Real.tendsto_exp_atBot.comp hc
    simpa using h0.neg
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa using this

theorem phi_eq (w : ℝ) :
    phi w = w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  unfold phi
  congr 2
  ring

theorem phi_div_eq (w : ℝ) (hw : w ≠ 0) :
    phi w / w = w * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  rw [phi_eq]
  rw [div_eq_iff hw]
  ring

/-- A coarse integrable envelope for `φ` on `w > 0`. -/
theorem phi_le_gaussian {w : ℝ} (hw : 0 < w) :
    phi w ≤ w * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
  have hA0 : 0 ≤ w * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by positivity
  have hwle : w ≤ Real.exp (w ^ 2 / 4) := by
    have h := Real.add_one_le_exp (w ^ 2 / 4)
    nlinarith [sq_nonneg (w - 2)]
  have hneg : Real.exp (-(1 / 4 : ℝ) * w ^ 2) = (Real.exp (w ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hA : w * Real.exp (-(1 / 4 : ℝ) * w ^ 2) ≤ 1 := by
    rw [hneg, mul_inv_le_iff₀ (Real.exp_pos _)]
    simpa using hwle
  have hsplit : -(1 / 2 : ℝ) * w ^ 2 =
      (-(1 / 4 : ℝ) * w ^ 2) + (-(1 / 4 : ℝ) * w ^ 2) := by ring
  have hphi : phi w = (w * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) ^ 2 := by
    rw [phi_eq, hsplit, Real.exp_add]
    ring
  rw [hphi]
  nlinarith [mul_le_mul_of_nonneg_left hA hA0]

theorem phi_integrableOn_Ioi : IntegrableOn phi (Set.Ioi (0 : ℝ)) := by
  have hg : Integrable (fun w : ℝ => w * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  refine Integrable.mono' (μ := volume.restrict (Set.Ioi 0)) hg.integrableOn ?_ ?_
  · exact phi_measurable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold phi; positivity)]
    exact phi_le_gaussian hw

/-- The unordered support strip of `etaTwo (u/w)`. -/
def supportStrip : Set (ℝ × ℝ) :=
  {p | (p.1 / 4 < p.2 ∧ p.2 < p.1) ∨ (p.1 < p.2 ∧ p.2 < p.1 / 4)}

theorem supportStrip_measurable : MeasurableSet supportStrip := by
  unfold supportStrip
  measurability

theorem mem_supportStrip_of_etaTwo_ne_zero {w u : ℝ} (h : etaTwo (u / w) ≠ 0) :
    (w, u) ∈ supportStrip := by
  have hr : u / w ∈ Set.Ioo (1 / 4 : ℝ) 1 := by
    by_contra hn
    exact h (eta2_eq_zero hn)
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · right
    refine ⟨by simpa using (div_lt_iff_of_neg hw).1 hr.2, ?_⟩
    have h := (lt_div_iff_of_neg hw).1 hr.1
    nlinarith
  · norm_num [etaTwo] at h
  · left
    refine ⟨?_, by simpa using (div_lt_iff₀ hw).1 hr.2⟩
    have h := (lt_div_iff₀ hw).1 hr.1
    nlinarith

noncomputable def fourPhase (t u : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (-(t * u)) : ℝ) * Complex.I)

theorem fourPhase_norm (t u : ℝ) : ‖fourPhase t u‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem fourPhase_measurable (t : ℝ) : Measurable (fourPhase t) := by
  unfold fourPhase
  fun_prop

noncomputable def convIntegrand (t w u : ℝ) : ℂ :=
  ((etaTwo (u / w) * phi w / w : ℝ) : ℂ) * fourPhase t u

noncomputable def supportEnvelope (p : ℝ × ℝ) : ℝ :=
  supportStrip.indicator (fun p => 3 * |phi p.1 / p.1|) p

theorem supportEnvelope_nonneg (p : ℝ × ℝ) : 0 ≤ supportEnvelope p := by
  unfold supportEnvelope
  by_cases hp : p ∈ supportStrip
  · rw [Set.indicator_of_mem hp]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  · rw [Set.indicator_of_notMem hp]

theorem norm_convIntegrand_le_envelope (t w u : ℝ) :
    ‖convIntegrand t w u‖ ≤ supportEnvelope (w, u) := by
  have hA : 0 ≤ etaTwo (u / w) := eta2_nonneg _
  have hphi : 0 ≤ phi w := by unfold phi; positivity
  have hnormA : ‖((etaTwo (u / w) * phi w / w : ℝ) : ℂ)‖ =
      etaTwo (u / w) * |phi w / w| := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hA, abs_of_nonneg hphi]
    ring
  rw [convIntegrand, Complex.norm_mul, fourPhase_norm, mul_one, hnormA]
  by_cases hp : (w, u) ∈ supportStrip
  · rw [supportEnvelope, Set.indicator_of_mem hp]
    exact mul_le_mul_of_nonneg_right (eta2_le _) (abs_nonneg _)
  · have hzero : etaTwo (u / w) = 0 := by
      by_contra hne
      exact hp (mem_supportStrip_of_etaTwo_ne_zero hne)
    simp only [hzero, zero_mul, zero_div, Complex.ofReal_zero, zero_mul, norm_zero]
    exact supportEnvelope_nonneg _

theorem supportEnvelope_measurable : Measurable supportEnvelope := by
  have h : Measurable (fun p : ℝ × ℝ => 3 * |phi p.1 / p.1|) :=
    measurable_const.mul (((phi_measurable.comp measurable_fst).div measurable_fst).abs)
  exact h.indicator supportStrip_measurable

theorem convIntegrand_uncurry_measurable (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => convIntegrand t p.1 p.2) := by
  have hreal : Measurable (fun p : ℝ × ℝ => etaTwo (p.2 / p.1) * phi p.1 / p.1) :=
    ((eta2_measurable.comp (measurable_snd.div measurable_fst)).mul
      (phi_measurable.comp measurable_fst)).div measurable_fst
  have hc : Measurable (fun p : ℝ × ℝ =>
      ((etaTwo (p.2 / p.1) * phi p.1 / p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hreal
  exact hc.mul ((fourPhase_measurable t).comp measurable_snd)

theorem supportEnvelope_section_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (fun u : ℝ => supportEnvelope (w, u)) := by
  have heq : (fun u : ℝ => supportEnvelope (w, u)) =
      (Set.Ioo (w / 4) w).indicator (fun _ => 3 * |phi w / w|) := by
    funext u
    by_cases hu : u ∈ Set.Ioo (w / 4) w
    · have hp : (w, u) ∈ supportStrip := by
        left
        exact hu
      rw [supportEnvelope, Set.indicator_of_mem hp, Set.indicator_of_mem hu]
    · have hp : (w, u) ∉ supportStrip := by
        intro h
        rcases h with h | h
        · exact hu ⟨h.1, h.2⟩
        · nlinarith
      rw [supportEnvelope, Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  rw [heq, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

theorem supportEnvelope_inner_integral {w : ℝ} (hw : 0 < w) :
    ∫ u : ℝ, ‖supportEnvelope (w, u)‖ = (9 / 4 : ℝ) * phi w := by
  have hc : 0 ≤ 3 * |phi w / w| := by positivity
  have heq : (fun u : ℝ => ‖supportEnvelope (w, u)‖) =
      (Set.Ioo (w / 4) w).indicator (fun _ => 3 * |phi w / w|) := by
    funext u
    rw [Real.norm_eq_abs, abs_of_nonneg (supportEnvelope_nonneg _)]
    by_cases hu : u ∈ Set.Ioo (w / 4) w
    · have hp : (w, u) ∈ supportStrip := Or.inl hu
      rw [supportEnvelope, Set.indicator_of_mem hp, Set.indicator_of_mem hu]
    · have hp : (w, u) ∉ supportStrip := by
        intro h
        rcases h with h | h
        · exact hu ⟨h.1, h.2⟩
        · nlinarith
      rw [supportEnvelope, Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  have habs : |phi w / w| = phi w / w :=
    abs_of_nonneg (div_nonneg (by unfold phi; positivity) hw.le)
  rw [habs]
  field_simp [hw.ne']
  ring

theorem supportEnvelope_prod_integrable :
    Integrable supportEnvelope
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  have hmeas : AEStronglyMeasurable supportEnvelope (ν.prod volume) :=
    supportEnvelope_measurable.aestronglyMeasurable
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact supportEnvelope_section_integrable hw
  · have heq : (fun w : ℝ => ∫ u : ℝ, ‖supportEnvelope (w, u)‖) =ᵐ[ν]
        fun w => (9 / 4 : ℝ) * phi w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact supportEnvelope_inner_integral hw
    exact (phi_integrableOn_Ioi.const_mul (9 / 4)).congr heq.symm

theorem convIntegrand_prod_integrable (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => convIntegrand t p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  refine supportEnvelope_prod_integrable.mono
    (convIntegrand_uncurry_measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (supportEnvelope_nonneg p)]
  exact norm_convIntegrand_le_envelope t p.1 p.2

theorem fourier_etaU_eq_integral (t : ℝ) :
    𝓕 (fun u => (etaU u : ℂ)) t =
      ∫ u : ℝ, (etaU u : ℂ) * fourPhase t u := by
  rw [Real.fourier_eq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  simp only [Real.inner_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    fourPhase]
  rw [mul_comm (Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I)) (etaU u : ℂ)]
  apply congrArg (fun z : ℂ => (etaU u : ℂ) * z)
  apply congrArg Complex.exp
  push_cast
  ring

theorem fourPhase_eq_expCircle (t u v : ℝ) :
    fourPhase t (u * v) = TaoFivePrimes.expCircle (-(t * u) * v) := by
  unfold fourPhase TaoFivePrimes.expCircle
  congr 1
  push_cast
  ring

noncomputable def etaTwoScaledFourier (t w : ℝ) : ℂ :=
  ∫ u : ℝ, (etaTwo (u / w) : ℂ) * fourPhase t u

theorem norm_etaTwoScaledFourier_le {t w : ℝ} (ht : t ≠ 0) (hw : 0 < w) :
    ‖etaTwoScaledFourier t w‖ ≤ 8 * Real.log 2 / (2 * Real.pi * |t|) := by
  let s : ℝ := -(t * w)
  have hs : s ≠ 0 := by dsimp [s]; exact neg_ne_zero.mpr (mul_ne_zero ht hw.ne')
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => (etaTwo (u / w) : ℂ) * fourPhase t u) w
  have habsw : |w⁻¹| = w⁻¹ := abs_of_pos (inv_pos.mpr hw)
  rw [habsw] at hscale
  have hscale' : etaTwoScaledFourier t w =
      w • ∫ v : ℝ, (etaTwo v : ℂ) * TaoFivePrimes.expCircle (s * v) := by
    have h1 : ∫ v : ℝ, (etaTwo ((w * v) / w) : ℂ) * fourPhase t (w * v) =
        w⁻¹ • etaTwoScaledFourier t w := by
      simpa [etaTwoScaledFourier] using hscale
    have h2 : ∫ v : ℝ, (etaTwo ((w * v) / w) : ℂ) * fourPhase t (w * v) =
        ∫ v : ℝ, (etaTwo v : ℂ) * TaoFivePrimes.expCircle (s * v) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with v
      rw [mul_div_cancel_left₀ v hw.ne', fourPhase_eq_expCircle]
    rw [h2] at h1
    rw [h1]
    simp [smul_smul, hw.ne']
  rw [hscale']
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  have hsource := TaoFivePrimes.eta0_fourier_decay_variation_source s hs
  rw [eta0_eq_etaTwo] at hsource
  have hsabs : |s| = |t| * w := by
    dsimp [s]
    rw [abs_neg, abs_mul, abs_of_pos hw]
  calc w * ‖∫ v : ℝ, (etaTwo v : ℂ) * TaoFivePrimes.expCircle (s * v)‖
      ≤ w * (8 * Real.log 2 / (2 * Real.pi * |s|)) :=
        mul_le_mul_of_nonneg_left hsource hw.le
    _ = 8 * Real.log 2 / (2 * Real.pi * |t|) := by
        rw [hsabs]
        field_simp [Real.pi_ne_zero, ht, hw.ne', abs_ne_zero.mpr ht]

theorem convIntegrand_inner_eq (t u : ℝ) :
    (∫ w : ℝ in Set.Ioi (0 : ℝ), convIntegrand t w u) =
      (etaU u : ℂ) * fourPhase t u := by
  have h := MeasureTheory.integral_mul_const
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (fourPhase t u)
    (fun w : ℝ => (etaTwo (u / w) * phi w / w : ℝ) : ℝ → ℂ)
  change (∫ w : ℝ in Set.Ioi (0 : ℝ),
    ((etaTwo (u / w) * phi w / w : ℝ) : ℂ) * fourPhase t u) = _
  rw [h]
  congr 1
  exact integral_ofReal

theorem convIntegrand_section_eq (t w : ℝ) :
    (∫ u : ℝ, convIntegrand t w u) =
      ((phi w / w : ℝ) : ℂ) * etaTwoScaledFourier t w := by
  have hpoint : ∀ u, convIntegrand t w u =
      ((phi w / w : ℝ) : ℂ) * ((etaTwo (u / w) : ℂ) * fourPhase t u) := by
    intro u
    unfold convIntegrand
    push_cast
    ring
  calc ∫ u : ℝ, convIntegrand t w u =
      ∫ u : ℝ, ((phi w / w : ℝ) : ℂ) *
        ((etaTwo (u / w) : ℂ) * fourPhase t u) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        exact hpoint u
    _ = ((phi w / w : ℝ) : ℂ) * etaTwoScaledFourier t w := by
        rw [MeasureTheory.integral_const_mul]
        rfl

theorem norm_convIntegrand_section_le {t w : ℝ} (ht : t ≠ 0) (hw : 0 < w) :
    ‖∫ u : ℝ, convIntegrand t w u‖ ≤
      (8 * Real.log 2 / (2 * Real.pi * |t|)) *
        (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by
  rw [convIntegrand_section_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hphi : 0 ≤ phi w := by unfold phi; positivity
  have habs : |phi w / w| = phi w / w :=
    abs_of_nonneg (div_nonneg hphi hw.le)
  rw [habs, phi_div_eq w hw.ne']
  have hpos : 0 ≤ w * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by positivity
  have h := mul_le_mul_of_nonneg_left (norm_etaTwoScaledFourier_le ht hw) hpos
  nlinarith [h]

theorem norm_fourier_etaU_le_first_book {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (etaU u : ℂ)) t‖ ≤ 1 / |t| := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let C : ℝ := 8 * Real.log 2 / (2 * Real.pi * |t|)
  let g : ℝ → ℂ := fun w => ∫ u : ℝ, convIntegrand t w u
  have hprod := convIntegrand_prod_integrable t
  have hprod' : Integrable (Function.uncurry fun w u => convIntegrand t w u)
      (ν.prod volume) := hprod
  have hswap := MeasureTheory.integral_integral_swap hprod'
  have hFourierIter :
      𝓕 (fun u => (etaU u : ℂ)) t = ∫ w : ℝ in Set.Ioi (0 : ℝ), g w := by
    rw [fourier_etaU_eq_integral]
    have hinner : (fun u : ℝ => (etaU u : ℂ) * fourPhase t u) =
        fun u : ℝ => ∫ w : ℝ in Set.Ioi (0 : ℝ), convIntegrand t w u := by
      funext u
      exact (convIntegrand_inner_eq t u).symm
    rw [hinner]
    exact hswap.symm
  rw [hFourierIter]
  have hgint : IntegrableOn
      (fun w : ℝ => C * (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)))
      (Set.Ioi (0 : ℝ)) :=
    (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn.const_mul C
  have hbound : ∀ᵐ w ∂ν, ‖g w‖ ≤
      C * (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact norm_convIntegrand_section_le ht hw
  have hnorm := norm_integral_le_of_norm_le (μ := ν) hgint hbound
  calc ‖∫ w : ℝ in Set.Ioi (0 : ℝ), g w‖
      ≤ ∫ w : ℝ in Set.Ioi (0 : ℝ),
          C * (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := hnorm
    _ = C * ∫ w : ℝ in Set.Ioi (0 : ℝ),
          w * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
        rw [MeasureTheory.integral_const_mul]
    _ = C := by rw [integral_w_exp_neg_sq_half, mul_one]
    _ ≤ 1 / |t| := by
      have hlog : 8 * Real.log 2 < 2 * Real.pi := by
        have h2 := Real.log_two_lt_d9
        have hp := Real.pi_gt_three
        nlinarith
      have hden : 0 < 2 * Real.pi * |t| := by positivity
      have htabs : 0 < |t| := abs_pos.mpr ht
      dsimp [C]
      rw [div_le_div_iff₀ hden htabs]
      nlinarith

end Helfgott

theorem norm_fourier_etaU_le_first_book {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (Helfgott.etaU u : ℂ)) t‖ ≤ 1 / |t| :=
  Helfgott.norm_fourier_etaU_le_first_book ht

theorem solution {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (Helfgott.etaU u : ℂ)) t‖ ≤ 1 / |t| :=
  norm_fourier_etaU_le_first_book ht


