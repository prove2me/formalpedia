-- Prove2me | solution 1 for AtomicOrbitalSim.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:54.626543+00:00
-- url     : https://prove2.me/submissions/f3566b43-55e5-4da3-9767-c479631c6d64

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic
import Definitions.hex_fa.hex_7f.Def_AtomicOrbitalSim_Coefficients
import Theorems.hex_92.hex_fe.Thm_AtomicOrbitalSim_endmatter_pointwise_decay

set_option autoImplicit false

open MeasureTheory

open AtomicOrbitalSim

private lemma ae_ne_pt (c : E3) : ∀ᵐ x ∂(volume : Measure E3), x ≠ c := by
  rw [ae_iff]
  simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
  exact measure_singleton c

private lemma ball_vol : (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- `∫_{ℝ³} e^{-a|x|} dx = 8π/a³`, together with integrability. -/
private lemma integral_exp_neg_norm (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E3 => Real.exp (-a * ‖x‖)) ∧
      ∫ x : E3, Real.exp (-a * ‖x‖) = 8 * Real.pi / a ^ 3 := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have hrad : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E3 - 1) • Real.exp (-a * y)
      = 2 / a ^ 3 := by
    rw [hdim]
    have h1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • Real.exp (-a * y)
        = ∫ y in Set.Ioi (0 : ℝ), y ^ ((3 : ℝ) - 1) * Real.exp (-(a * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      have : y ^ ((3 : ℝ) - 1) = y ^ (2 : ℕ) := by
        rw [show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp only [smul_eq_mul, this, neg_mul]
    rw [h1, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) ha]
    have hG : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG, Real.div_rpow (by norm_num) ha.le, Real.one_rpow,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hint_rad : IntegrableOn
      (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • Real.exp (-a * y)) (Set.Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hrad]
    positivity
  refine ⟨?_, ?_⟩
  · exact (integrable_fun_norm_addHaar (volume : Measure E3)
      (f := fun y : ℝ => Real.exp (-a * y))).mpr hint_rad
  · rw [integral_fun_norm_addHaar (volume : Measure E3) (fun y : ℝ => Real.exp (-a * y)), hrad,
      hdim, ball_vol, nsmul_eq_mul, smul_eq_mul]
    field_simp
    push_cast
    ring

/-- Translated version. -/
private lemma exp_int (a : ℝ) (ha : 0 < a) (c : E3) :
    Integrable (fun x : E3 => Real.exp (-a * ‖x - c‖)) ∧
      ∫ x : E3, Real.exp (-a * ‖x - c‖) = 8 * Real.pi / a ^ 3 := by
  obtain ⟨h1, h2⟩ := integral_exp_neg_norm a ha
  refine ⟨h1.comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun x : E3 => Real.exp (-a * ‖x‖)) c]
  exact h2

/-- The Coulomb kernel on a ball: `∫_{|x|<r} |x|⁻¹ = 2πr²`. -/
private lemma coul_ball (r : ℝ) (hr : 0 < r) :
    Integrable (fun x : E3 => if ‖x‖ < r then ‖x‖⁻¹ else 0) ∧
      ∫ x : E3, (if ‖x‖ < r then ‖x‖⁻¹ else 0) = 2 * Real.pi * r ^ 2 := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  set f : ℝ → ℝ := fun y => if y < r then y⁻¹ else 0 with hf
  have hcongr : ∀ y ∈ Set.Ioi (0:ℝ), y ^ (Module.finrank ℝ E3 - 1) • f y =
      (Set.Iio r).indicator (fun y => y) y := by
    intro y hy
    have hy0 : 0 < y := hy
    rw [hdim]
    simp only [hf, smul_eq_mul, Set.indicator_apply, Set.mem_Iio]
    split_ifs with h
    · field_simp
    · simp
  have hrad : ∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ E3 - 1) • f y = r ^ 2 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iio]
    have : Set.Ioi (0:ℝ) ∩ Set.Iio r = Set.Ioo 0 r := by
      ext y; simp [and_comm]
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_id]
    ring
  have hint_rad : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • f y) (Set.Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hrad]
    positivity
  refine ⟨?_, ?_⟩
  · exact (integrable_fun_norm_addHaar (volume : Measure E3) (f := f)).mpr hint_rad
  · rw [integral_fun_norm_addHaar (volume : Measure E3) f, hrad, hdim, ball_vol, nsmul_eq_mul,
      smul_eq_mul]
    push_cast
    ring

private lemma coul_ball_at (r : ℝ) (hr : 0 < r) (b : E3) :
    Integrable (fun x : E3 => if ‖x - b‖ < r then ‖x - b‖⁻¹ else 0) ∧
      ∫ x : E3, (if ‖x - b‖ < r then ‖x - b‖⁻¹ else 0) = 2 * Real.pi * r ^ 2 := by
  obtain ⟨h1, h2⟩ := coul_ball r hr
  refine ⟨h1.comp_sub_right b, ?_⟩
  rw [integral_sub_right_eq_self (fun x : E3 => if ‖x‖ < r then ‖x‖⁻¹ else 0) b]
  exact h2

private lemma meas_kernel (a : ℝ) (b c : E3) :
    Measurable (fun x : E3 => Real.exp (-a * ‖x - c‖) / ‖x - b‖) := by
  fun_prop

/-- Newton-type bound `∫ e^{-a|x-c|}/|x-b| dx ≤ K/max(1,|b-c|)`. -/
private lemma newton (a : ℝ) (ha : 0 < a) (b c : E3) :
    Integrable (fun x : E3 => Real.exp (-a * ‖x - c‖) / ‖x - b‖) ∧
      ∫ x : E3, Real.exp (-a * ‖x - c‖) / ‖x - b‖ ≤
        (2 * Real.pi + 40 * Real.pi / a ^ 3) / max 1 ‖b - c‖ := by
  obtain ⟨hb1, hb1v⟩ := coul_ball_at 1 one_pos b
  obtain ⟨he, hev⟩ := exp_int a ha c
  set f := fun x : E3 => Real.exp (-a * ‖x - c‖) / ‖x - b‖ with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => by simp only [hf]; positivity
  set g₁ := fun x : E3 => (if ‖x - b‖ < 1 then ‖x - b‖⁻¹ else 0) + Real.exp (-a * ‖x - c‖)
    with hg₁
  have hg₁i : Integrable g₁ := hb1.add he
  have hfg₁ : ∀ x, f x ≤ g₁ x := by
    intro x
    simp only [hf, hg₁]
    have hexp1 : Real.exp (-a * ‖x - c‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (x - c)])
    have hexp0 : 0 < Real.exp (-a * ‖x - c‖) := Real.exp_pos _
    split_ifs with h
    · have : Real.exp (-a * ‖x - c‖) / ‖x - b‖ ≤ ‖x - b‖⁻¹ := by
        rw [div_eq_mul_inv]
        calc _ ≤ 1 * ‖x - b‖⁻¹ :=
              mul_le_mul_of_nonneg_right hexp1 (inv_nonneg.mpr (norm_nonneg _))
          _ = _ := one_mul _
      linarith
    · push_neg at h
      rw [zero_add, div_le_iff₀ (by linarith)]
      nlinarith
  have hfi : Integrable f := Integrable.mono' hg₁i (meas_kernel a b c).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact hfg₁ x))
  refine ⟨hfi, ?_⟩
  have hI1 : ∫ x, f x ≤ 2 * Real.pi + 8 * Real.pi / a ^ 3 := by
    calc ∫ x, f x ≤ ∫ x, g₁ x := integral_mono hfi hg₁i hfg₁
      _ = 2 * Real.pi + 8 * Real.pi / a ^ 3 := by
        rw [integral_add hb1 he, hb1v, hev]
        ring
  by_cases hR : ‖b - c‖ ≤ 1
  · rw [max_eq_left hR, div_one]
    have : 8 * Real.pi / a ^ 3 ≤ 40 * Real.pi / a ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [Real.pi_pos]
    linarith
  · push_neg at hR
    set R := ‖b - c‖ with hRdef
    have hR0 : 0 < R := by linarith
    rw [max_eq_right hR.le]
    obtain ⟨hbR, hbRv⟩ := coul_ball_at (R / 2) (by positivity) b
    set g₂ := fun x : E3 => (2 / R) * Real.exp (-a * ‖x - c‖) +
      Real.exp (-a * R / 2) * (if ‖x - b‖ < R / 2 then ‖x - b‖⁻¹ else 0) with hg₂
    have hg₂i : Integrable g₂ := (he.const_mul _).add (hbR.const_mul _)
    have hfg₂ : ∀ x, f x ≤ g₂ x := by
      intro x
      simp only [hf, hg₂]
      have hexp0 : 0 < Real.exp (-a * ‖x - c‖) := Real.exp_pos _
      split_ifs with h
      · have htri : R ≤ ‖x - b‖ + ‖x - c‖ := by
          calc R = ‖b - c‖ := rfl
            _ = ‖(x - c) - (x - b)‖ := by congr 1; abel
            _ ≤ ‖x - c‖ + ‖x - b‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        have hxc : R / 2 < ‖x - c‖ := by linarith
        have hexp : Real.exp (-a * ‖x - c‖) ≤ Real.exp (-a * R / 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h1 : Real.exp (-a * ‖x - c‖) / ‖x - b‖ ≤ Real.exp (-a * R / 2) * ‖x - b‖⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (norm_nonneg _))
        have h2 : 0 ≤ 2 / R * Real.exp (-a * ‖x - c‖) := by positivity
        linarith
      · push_neg at h
        have hxb : 0 < ‖x - b‖ := by linarith
        rw [mul_zero, add_zero, div_le_iff₀ hxb]
        have : 1 ≤ 2 / R * ‖x - b‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
          linarith
        nlinarith
    have hI2 : ∫ x, f x ≤ 40 * Real.pi / (a ^ 3 * R) := by
      calc ∫ x, f x ≤ ∫ x, g₂ x := integral_mono hfi hg₂i hfg₂
        _ = 2 / R * (8 * Real.pi / a ^ 3) +
              Real.exp (-a * R / 2) * (2 * Real.pi * (R / 2) ^ 2) := by
          rw [integral_add (he.const_mul _) (hbR.const_mul _), integral_const_mul,
            integral_const_mul, hev, hbRv]
        _ ≤ 40 * Real.pi / (a ^ 3 * R) := by
          have ht : 0 < a * R / 2 := by positivity
          have hfact := Real.pow_div_factorial_le_exp (a * R / 2) ht.le 3
          have hEpos : 0 < Real.exp (-a * R / 2) := Real.exp_pos _
          have hE : Real.exp (-a * R / 2) * Real.exp (a * R / 2) = 1 := by
            rw [← Real.exp_add]
            ring_nf
            exact Real.exp_zero
          have hE3 : Real.exp (-a * R / 2) * (a * R / 2) ^ 3 ≤ 6 := by
            have h6 : (a * R / 2) ^ 3 ≤ 6 * Real.exp (a * R / 2) := by
              have : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
              rw [this] at hfact
              linarith [(div_le_iff₀ (by norm_num : (0:ℝ) < 6)).mp hfact]
            calc Real.exp (-a * R / 2) * (a * R / 2) ^ 3
                ≤ Real.exp (-a * R / 2) * (6 * Real.exp (a * R / 2)) :=
                  mul_le_mul_of_nonneg_left h6 hEpos.le
              _ = 6 := by rw [mul_left_comm, hE, mul_one]
          have key : 2 / R * (8 * Real.pi / a ^ 3) +
              Real.exp (-a * R / 2) * (2 * Real.pi * (R / 2) ^ 2) =
              (16 * Real.pi + 4 * Real.pi * (Real.exp (-a * R / 2) * (a * R / 2) ^ 3)) /
                (a ^ 3 * R) := by
            field_simp
            ring
          rw [key]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [Real.pi_pos]
    calc ∫ x, f x ≤ 40 * Real.pi / (a ^ 3 * R) := hI2
      _ = (40 * Real.pi / a ^ 3) / R := by field_simp
      _ ≤ (2 * Real.pi + 40 * Real.pi / a ^ 3) / R :=
          div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hR0.le

/-- `e^{-ζ|x-a₁|} e^{-ζ|x-a₂|} ≤ e^{-(ζ/2)|a₁-a₂|} e^{-(ζ/2)|x-c|}` for `c ∈ {a₁, a₂}`. -/
private lemma decay_prod (ζ : ℝ) (hζ : 0 < ζ) (a₁ a₂ c x : E3) (hc : c = a₁ ∨ c = a₂) :
    Real.exp (-ζ * ‖x - a₁‖) * Real.exp (-ζ * ‖x - a₂‖) ≤
      Real.exp (-(ζ / 2) * ‖a₁ - a₂‖) * Real.exp (-(ζ / 2) * ‖x - c‖) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ‖a₁ - a₂‖ ≤ ‖x - a₁‖ + ‖x - a₂‖ := by
    calc ‖a₁ - a₂‖ = ‖(x - a₂) - (x - a₁)‖ := by congr 1; abel
      _ ≤ ‖x - a₂‖ + ‖x - a₁‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have h2 : ‖x - c‖ ≤ ‖x - a₁‖ + ‖x - a₂‖ := by
    rcases hc with rfl | rfl
    · linarith [norm_nonneg (x - a₂)]
    · linarith [norm_nonneg (x - a₁)]
  nlinarith

/-- The Newton constant. -/
private noncomputable def KN (a : ℝ) : ℝ := 2 * Real.pi + 40 * Real.pi / a ^ 3

private lemma KN_pos (a : ℝ) (ha : 0 < a) : 0 < KN a := by
  unfold KN; positivity

/-- Core two-electron estimate for one pair of centres `c ∈ {a₁,a₂}`, `e ∈ {b₁,b₂}`. -/
private lemma two_core (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) (f₁ f₂ f₃ f₄ : E3 → ℝ)
    (a₁ a₂ b₁ b₂ c e : E3)
    (h₁ : ∀ x, x ≠ a₁ → |f₁ x| ≤ β * Real.exp (-ζ * ‖x - a₁‖))
    (h₂ : ∀ x, x ≠ a₂ → |f₂ x| ≤ β * Real.exp (-ζ * ‖x - a₂‖))
    (h₃ : ∀ x, x ≠ b₁ → |f₃ x| ≤ β * Real.exp (-ζ * ‖x - b₁‖))
    (h₄ : ∀ x, x ≠ b₂ → |f₄ x| ≤ β * Real.exp (-ζ * ‖x - b₂‖))
    (hc : c = a₁ ∨ c = a₂) (he : e = b₁ ∨ e = b₂) :
    |∫ x, ∫ y, f₁ x * f₂ x * f₃ y * f₄ y / ‖x - y‖| ≤
      β ^ 4 * KN (ζ / 2) ^ 2 / max 1 ‖c - e‖ *
        Real.exp (-(ζ / 2) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖)) := by
  have hζ2 : 0 < ζ / 2 := by positivity
  set K := KN (ζ / 2) with hK
  have hKpos : 0 < K := KN_pos _ hζ2
  set Ea := Real.exp (-(ζ / 2) * ‖a₁ - a₂‖) with hEa
  set Eb := Real.exp (-(ζ / 2) * ‖b₁ - b₂‖) with hEb
  -- outer bound function
  set G : E3 → ℝ := fun x => β ^ 4 * Ea * Eb * K *
    (Real.exp (-(ζ / 2) * ‖x - c‖) / max 1 ‖x - e‖) with hG
  have hGmeas : Measurable (fun x : E3 => Real.exp (-(ζ / 2) * ‖x - c‖) / max 1 ‖x - e‖) := by
    fun_prop
  obtain ⟨hexpc, hexpcv⟩ := exp_int (ζ / 2) hζ2 c
  have hGi0 : Integrable (fun x : E3 => Real.exp (-(ζ / 2) * ‖x - c‖) / max 1 ‖x - e‖) := by
    refine Integrable.mono' hexpc hGmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ max 1 ‖x - e‖ := le_max_left _ _
    have h0 : 0 < Real.exp (-(ζ / 2) * ‖x - c‖) := Real.exp_pos _
    nlinarith
  have hGi : Integrable G := hGi0.const_mul _
  -- the inner estimate
  have hinner : ∀ᵐ x ∂(volume : Measure E3),
      ‖∫ y, f₁ x * f₂ x * f₃ y * f₄ y / ‖x - y‖‖ ≤ G x := by
    filter_upwards [ae_ne_pt a₁, ae_ne_pt a₂] with x hx1 hx2
    have hfx : |f₁ x * f₂ x| ≤ β ^ 2 * (Ea * Real.exp (-(ζ / 2) * ‖x - c‖)) := by
      rw [abs_mul]
      calc |f₁ x| * |f₂ x| ≤ (β * Real.exp (-ζ * ‖x - a₁‖)) * (β * Real.exp (-ζ * ‖x - a₂‖)) :=
            mul_le_mul (h₁ x hx1) (h₂ x hx2) (abs_nonneg _) (by positivity)
        _ = β ^ 2 * (Real.exp (-ζ * ‖x - a₁‖) * Real.exp (-ζ * ‖x - a₂‖)) := by ring
        _ ≤ β ^ 2 * (Ea * Real.exp (-(ζ / 2) * ‖x - c‖)) :=
            mul_le_mul_of_nonneg_left (decay_prod ζ hζ a₁ a₂ c x hc) (by positivity)
    obtain ⟨hNi, hNv⟩ := newton (ζ / 2) hζ2 x e
    set H : E3 → ℝ := fun y => (β ^ 2 * (Ea * Real.exp (-(ζ / 2) * ‖x - c‖))) * (β ^ 2 * Eb) *
      (Real.exp (-(ζ / 2) * ‖y - e‖) / ‖y - x‖) with hH
    have hHi : Integrable H := hNi.const_mul _
    have hFH : ∀ᵐ y ∂(volume : Measure E3), ‖f₁ x * f₂ x * f₃ y * f₄ y / ‖x - y‖‖ ≤ H y := by
      filter_upwards [ae_ne_pt b₁, ae_ne_pt b₂] with y hy1 hy2
      have hfy : |f₃ y * f₄ y| ≤ β ^ 2 * (Eb * Real.exp (-(ζ / 2) * ‖y - e‖)) := by
        rw [abs_mul]
        calc |f₃ y| * |f₄ y| ≤ (β * Real.exp (-ζ * ‖y - b₁‖)) * (β * Real.exp (-ζ * ‖y - b₂‖)) :=
              mul_le_mul (h₃ y hy1) (h₄ y hy2) (abs_nonneg _) (by positivity)
          _ = β ^ 2 * (Real.exp (-ζ * ‖y - b₁‖) * Real.exp (-ζ * ‖y - b₂‖)) := by ring
          _ ≤ β ^ 2 * (Eb * Real.exp (-(ζ / 2) * ‖y - e‖)) :=
              mul_le_mul_of_nonneg_left (decay_prod ζ hζ b₁ b₂ e y he) (by positivity)
      rw [Real.norm_eq_abs, norm_sub_rev x y]
      have e1 : f₁ x * f₂ x * f₃ y * f₄ y / ‖y - x‖ = (f₁ x * f₂ x) * (f₃ y * f₄ y) * ‖y - x‖⁻¹ := by
        rw [div_eq_mul_inv]; ring
      rw [e1, abs_mul, abs_mul, abs_inv, abs_norm]
      have hinv : 0 ≤ ‖y - x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      calc |f₁ x * f₂ x| * |f₃ y * f₄ y| * ‖y - x‖⁻¹
          ≤ (β ^ 2 * (Ea * Real.exp (-(ζ / 2) * ‖x - c‖))) *
              (β ^ 2 * (Eb * Real.exp (-(ζ / 2) * ‖y - e‖))) * ‖y - x‖⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ hinv
            exact mul_le_mul hfx hfy (abs_nonneg _) (by positivity)
        _ = H y := by
            simp only [hH, div_eq_mul_inv]
            ring
    calc ‖∫ y, f₁ x * f₂ x * f₃ y * f₄ y / ‖x - y‖‖ ≤ ∫ y, H y :=
          norm_integral_le_of_norm_le hHi hFH
      _ = (β ^ 2 * (Ea * Real.exp (-(ζ / 2) * ‖x - c‖))) * (β ^ 2 * Eb) *
            ∫ y, Real.exp (-(ζ / 2) * ‖y - e‖) / ‖y - x‖ := integral_const_mul _ _
      _ ≤ (β ^ 2 * (Ea * Real.exp (-(ζ / 2) * ‖x - c‖))) * (β ^ 2 * Eb) *
            (K / max 1 ‖x - e‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hK]
          unfold KN
          exact hNv
      _ = G x := by
          simp only [hG]
          field_simp
  -- outer integral
  have hout : ∫ x, G x ≤ β ^ 4 * Ea * Eb * K * (K / max 1 ‖c - e‖) := by
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨hNi2, hNv2⟩ := newton (ζ / 2) hζ2 e c
    calc ∫ x, Real.exp (-(ζ / 2) * ‖x - c‖) / max 1 ‖x - e‖
        ≤ ∫ x, Real.exp (-(ζ / 2) * ‖x - c‖) / ‖x - e‖ := by
          apply integral_mono_ae hGi0 hNi2
          filter_upwards [ae_ne_pt e] with x hx
          have hpos : 0 < ‖x - e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
          apply div_le_div_of_nonneg_left (by positivity) hpos (le_max_right _ _)
      _ ≤ K / max 1 ‖e - c‖ := by rw [hK]; unfold KN; exact hNv2
      _ = K / max 1 ‖c - e‖ := by rw [norm_sub_rev]
  calc |∫ x, ∫ y, f₁ x * f₂ x * f₃ y * f₄ y / ‖x - y‖|
      = ‖∫ x, ∫ y, f₁ x * f₂ x * f₃ y * f₄ y / ‖x - y‖‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, G x := norm_integral_le_of_norm_le hGi hinner
    _ ≤ β ^ 4 * Ea * Eb * K * (K / max 1 ‖c - e‖) := hout
    _ = β ^ 4 * K ^ 2 / max 1 ‖c - e‖ * Real.exp (-(ζ / 2) * (‖a₁ - a₂‖ + ‖b₁ - b₂‖)) := by
        rw [hEa, hEb, mul_add, Real.exp_add]
        field_simp

/-- The two-electron bound with the maximal pair distance. -/
private lemma two_bound (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) {n L : ℕ} (r : Fin n → E3)
    (χ : Fin n × Fin L → E3 → ℝ)
    (hpt : ∀ p x, x ≠ r p.1 → |χ p x| ≤ β * Real.exp (-ζ * ‖x - r p.1‖))
    (p q s t : Fin n × Fin L) :
    |twoElectron χ p q s t| ≤ β ^ 4 * KN (ζ / 2) ^ 2 *
      (1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1)) *
      Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖)) := by
  have hex : ∃ c e : E3, (c = r p.1 ∨ c = r q.1) ∧ (e = r s.1 ∨ e = r t.1) ∧
      ‖c - e‖ = maxPairDist r p.1 q.1 s.1 t.1 := by
    unfold maxPairDist
    rcases max_choice (max ‖r p.1 - r s.1‖ ‖r p.1 - r t.1‖)
      (max ‖r q.1 - r s.1‖ ‖r q.1 - r t.1‖) with h1 | h1
    · rw [h1]
      rcases max_choice ‖r p.1 - r s.1‖ ‖r p.1 - r t.1‖ with h2 | h2
      · exact ⟨r p.1, r s.1, Or.inl rfl, Or.inl rfl, h2.symm⟩
      · exact ⟨r p.1, r t.1, Or.inl rfl, Or.inr rfl, h2.symm⟩
    · rw [h1]
      rcases max_choice ‖r q.1 - r s.1‖ ‖r q.1 - r t.1‖ with h2 | h2
      · exact ⟨r q.1, r s.1, Or.inr rfl, Or.inl rfl, h2.symm⟩
      · exact ⟨r q.1, r t.1, Or.inr rfl, Or.inr rfl, h2.symm⟩
  obtain ⟨c, e, hc, he, hce⟩ := hex
  have h := two_core β ζ hβ hζ (χ p) (χ q) (χ s) (χ t) (r p.1) (r q.1) (r s.1) (r t.1) c e
    (hpt p) (hpt q) (hpt s) (hpt t) hc he
  rw [hce] at h
  unfold twoElectron
  calc _ ≤ β ^ 4 * KN (ζ / 2) ^ 2 / max 1 (maxPairDist r p.1 q.1 s.1 t.1) *
        Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖)) := h
    _ = _ := by ring

/-- The kinetic term. -/
private lemma kin_bound (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) (f g : E3 → ℝ) (a b : E3)
    (hf : HasDecay f a β ζ) (hg : HasDecay g b β ζ) :
    |∫ x, inner ℝ (gradient f x) (gradient g x)| ≤
      β ^ 2 * ζ ^ 2 * (8 * Real.pi / (ζ / 2) ^ 3) * Real.exp (-(ζ / 2) * ‖a - b‖) := by
  have hζ2 : 0 < ζ / 2 := by positivity
  obtain ⟨hei, hev⟩ := exp_int (ζ / 2) hζ2 a
  set G := fun x : E3 => β ^ 2 * ζ ^ 2 * Real.exp (-(ζ / 2) * ‖a - b‖) *
    Real.exp (-(ζ / 2) * ‖x - a‖) with hG
  have hGi : Integrable G := hei.const_mul _
  have hbound : ∀ᵐ x ∂(volume : Measure E3),
      ‖inner ℝ (gradient f x) (gradient g x)‖ ≤ G x := by
    filter_upwards [ae_ne_pt a, ae_ne_pt b] with x hxa hxb
    obtain ⟨_, hfx⟩ := hf x hxa
    obtain ⟨_, hgx⟩ := hg x hxb
    rw [Real.norm_eq_abs]
    calc |inner ℝ (gradient f x) (gradient g x)| ≤ ‖gradient f x‖ * ‖gradient g x‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (β * ζ * Real.exp (-ζ * ‖x - a‖)) * (β * ζ * Real.exp (-ζ * ‖x - b‖)) :=
          mul_le_mul hfx hgx (norm_nonneg _) (by positivity)
      _ = β ^ 2 * ζ ^ 2 * (Real.exp (-ζ * ‖x - a‖) * Real.exp (-ζ * ‖x - b‖)) := by ring
      _ ≤ β ^ 2 * ζ ^ 2 * (Real.exp (-(ζ / 2) * ‖a - b‖) * Real.exp (-(ζ / 2) * ‖x - a‖)) :=
          mul_le_mul_of_nonneg_left (decay_prod ζ hζ a b a x (Or.inl rfl)) (by positivity)
      _ = G x := by simp only [hG]; ring
  calc |∫ x, inner ℝ (gradient f x) (gradient g x)|
      = ‖∫ x, inner ℝ (gradient f x) (gradient g x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, G x := norm_integral_le_of_norm_le hGi hbound
    _ = _ := by
        simp only [hG]
        rw [integral_const_mul, hev]
        ring

/-- The nuclear-attraction term. -/
private lemma nuc_bound (β ζ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ) {n : ℕ} (r : Fin n → E3)
    (Z : Fin n → ℕ) (Zmax : ℕ) (hZ : ∀ I, Z I ≤ Zmax) (f g : E3 → ℝ) (a b : E3)
    (hf : ∀ x, x ≠ a → |f x| ≤ β * Real.exp (-ζ * ‖x - a‖))
    (hg : ∀ x, x ≠ b → |g x| ≤ β * Real.exp (-ζ * ‖x - b‖)) :
    |∫ x, f x * nuclearPotential r Z x * g x| ≤
      β ^ 2 * Zmax * Real.exp (-(ζ / 2) * ‖a - b‖) * ∑ I, KN (ζ / 2) / max 1 ‖r I - a‖ := by
  have hζ2 : 0 < ζ / 2 := by positivity
  set E := Real.exp (-(ζ / 2) * ‖a - b‖) with hE
  set G := fun x : E3 => β ^ 2 * Zmax * E *
    ∑ I, Real.exp (-(ζ / 2) * ‖x - a‖) / ‖x - r I‖ with hG
  have hGi : Integrable G :=
    (integrable_finsetSum _ (fun I _ => (newton (ζ / 2) hζ2 (r I) a).1)).const_mul _
  have hbound : ∀ᵐ x ∂(volume : Measure E3),
      ‖f x * nuclearPotential r Z x * g x‖ ≤ G x := by
    filter_upwards [ae_ne_pt a, ae_ne_pt b] with x hxa hxb
    have hV : |nuclearPotential r Z x| ≤ ∑ I, (Zmax : ℝ) / ‖x - r I‖ := by
      unfold nuclearPotential
      rw [abs_neg]
      calc |∑ I, (Z I : ℝ) / ‖x - r I‖| ≤ ∑ I, |(Z I : ℝ) / ‖x - r I‖| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ I, (Zmax : ℝ) / ‖x - r I‖ := by
          apply Finset.sum_le_sum
          intro I _
          rw [abs_div, abs_norm, Nat.abs_cast]
          apply div_le_div_of_nonneg_right _ (norm_nonneg _)
          exact_mod_cast hZ I
    have hfg : |f x| * |g x| ≤ β ^ 2 * (E * Real.exp (-(ζ / 2) * ‖x - a‖)) := by
      calc |f x| * |g x| ≤ (β * Real.exp (-ζ * ‖x - a‖)) * (β * Real.exp (-ζ * ‖x - b‖)) :=
            mul_le_mul (hf x hxa) (hg x hxb) (abs_nonneg _) (by positivity)
        _ = β ^ 2 * (Real.exp (-ζ * ‖x - a‖) * Real.exp (-ζ * ‖x - b‖)) := by ring
        _ ≤ β ^ 2 * (E * Real.exp (-(ζ / 2) * ‖x - a‖)) :=
            mul_le_mul_of_nonneg_left (decay_prod ζ hζ a b a x (Or.inl rfl)) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f x| * |nuclearPotential r Z x| * |g x|
        = (|f x| * |g x|) * |nuclearPotential r Z x| := by ring
      _ ≤ (β ^ 2 * (E * Real.exp (-(ζ / 2) * ‖x - a‖))) * (∑ I, (Zmax : ℝ) / ‖x - r I‖) :=
          mul_le_mul hfg hV (abs_nonneg _) (by positivity)
      _ = G x := by
          simp only [hG]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
  calc |∫ x, f x * nuclearPotential r Z x * g x|
      = ‖∫ x, f x * nuclearPotential r Z x * g x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, G x := norm_integral_le_of_norm_le hGi hbound
    _ = β ^ 2 * Zmax * E * ∑ I, ∫ x, Real.exp (-(ζ / 2) * ‖x - a‖) / ‖x - r I‖ := by
        simp only [hG]
        rw [integral_const_mul, integral_finsetSum _ (fun I _ => (newton (ζ / 2) hζ2 (r I) a).1)]
    _ ≤ β ^ 2 * Zmax * E * ∑ I, KN (ζ / 2) / max 1 ‖r I - a‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro I _
        have h := (newton (ζ / 2) hζ2 (r I) a).2
        unfold KN
        exact h

/-- Packing in a finite-dimensional inner product space with a Haar measure. -/
private lemma pack_card_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {n : ℕ} (q : Fin n → F) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ I J, I ≠ J → δ ≤ ‖q I - q J‖) (I : Fin n) (s : ℝ) (hs : 0 ≤ s) :
    ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) * (δ / 2) ^ (Module.finrank ℝ F) ≤
      (s + δ / 2) ^ (Module.finrank ℝ F) := by
  set T := Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s) with hT
  have hδ2 : (0:ℝ) < δ / 2 := by positivity
  have hdisj : (T : Set (Fin n)).PairwiseDisjoint (fun J => Metric.ball (q J) (δ / 2)) := by
    intro J _ K _ hJK
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hxJ hxK
    have h1 := hsep J K hJK
    rw [Metric.mem_ball] at hxJ hxK
    have h2 : dist (q J) (q K) ≤ dist x (q J) + dist x (q K) := dist_triangle_left _ _ _
    rw [dist_eq_norm] at h2
    linarith
  have hsub : (⋃ J ∈ T, Metric.ball (q J) (δ / 2)) ⊆ Metric.ball (q I) (s + δ / 2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [Metric.mem_ball] at hxJ ⊢
    have hJ' : ‖q I - q J‖ ≤ s := (Finset.mem_filter.mp hJ).2
    have h3 : dist (q J) (q I) = ‖q I - q J‖ := by rw [dist_eq_norm, norm_sub_rev]
    calc dist x (q I) ≤ dist x (q J) + dist (q J) (q I) := dist_triangle _ _ _
      _ < s + δ / 2 := by linarith
  have hvol := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun J _ => measurableSet_ball)] at hvol
  simp only [Measure.addHaar_ball_of_pos μ _ hδ2] at hvol
  rw [Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < s + δ / 2),
    Finset.sum_const, nsmul_eq_mul] at hvol
  set V := μ (Metric.ball 0 1)
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos μ (0 : F) one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at hvol
  have h4 := (ENNReal.mul_le_mul_iff_left hV0 hVt).mp hvol
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

/-- The counting bound `#{J : |r_I − r_J| ≤ s} ≤ (3s/δ)^d` for `s ≥ δ` in dimension `≤ d`. -/
private lemma count_gen {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {n d : ℕ} (q : Fin n → F)
    (hdim : Module.finrank ℝ F ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ I J, I ≠ J → δ ≤ ‖q I - q J‖) (I : Fin n) (s : ℝ) (hs : δ ≤ s) :
    ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  have h1 := pack_card_gen (Measure.addHaar : Measure F) q δ hδ hsep I s (by linarith)
  set k := Module.finrank ℝ F
  have hδ2 : (0:ℝ) < (δ / 2) ^ k := by positivity
  have hratio : 1 ≤ (s + δ / 2) / (δ / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : ((Finset.univ.filter (fun J => ‖q I - q J‖ ≤ s)).card : ℝ) ≤
      ((s + δ / 2) / (δ / 2)) ^ k := by
    rw [div_pow, le_div_iff₀ hδ2]
    exact h1
  have h3 : ((s + δ / 2) / (δ / 2)) ^ k ≤ ((s + δ / 2) / (δ / 2)) ^ d :=
    pow_le_pow_right₀ hratio hdim
  have h4 : ((s + δ / 2) / (δ / 2)) ^ d ≤ (3 * s / δ) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hδ]
    nlinarith
  linarith

/-- The counting bound for nuclei in a `d`-dimensional configuration. -/
private lemma count_E3 (d : ℕ) (δ : ℝ) (hδ : 0 < δ) {n : ℕ} (r : Fin n → E3)
    (hsep : IsSeparated r δ) (hdim : IsDimConfig d r) (I : Fin n) :
    ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d := by
  intro s hs
  set V := vectorSpan ℝ (Set.range r) with hV
  have hmem : ∀ J, r J - r I ∈ V := fun J =>
    vsub_mem_vectorSpan ℝ (Set.mem_range_self J) (Set.mem_range_self I)
  let q : Fin n → V := fun J => ⟨r J - r I, hmem J⟩
  have hq : ∀ J K, ‖q J - q K‖ = ‖r J - r K‖ := by
    intro J K
    show ‖((r J - r I) - (r K - r I) : E3)‖ = _
    congr 1
    abel
  have hsepq : ∀ J K, J ≠ K → δ ≤ ‖q J - q K‖ := by
    intro J K hJK
    rw [hq]
    exact hsep J K hJK
  have h := count_gen q hdim δ hδ hsepq I s hs
  simpa only [hq] using h

/-- Multiscale bound: for `t ≥ δ`, `1/t ≤ Σ_{k<K} 1[t < 2^{k+1}δ]/(2^kδ) + 1/(2^Kδ)`. -/
private lemma inv_le_scales (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : δ ≤ t) (K : ℕ) :
    1 / t ≤ ∑ k ∈ Finset.range K, (if t < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else 0) +
      1 / (2 ^ K * δ) := by
  have ht0 : 0 < t := lt_of_lt_of_le hδ ht
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
    exact one_div_le_one_div_of_le hδ ht
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ ∑ k ∈ Finset.range K,
        (if t < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else (0:ℝ)) := by
      apply Finset.sum_nonneg
      intro k _
      split_ifs <;> positivity
    by_cases h : t < 2 ^ (K + 1) * δ
    · rw [if_pos h]
      have : (0:ℝ) ≤ 1 / (2 ^ (K + 1) * δ) := by positivity
      linarith
    · rw [if_neg h]
      push_neg at h
      have h1 : 1 / t ≤ 1 / (2 ^ (K + 1) * δ) := one_div_le_one_div_of_le (by positivity) h
      linarith

/-- The inverse-distance sum, for any number `K` of scales. -/
private lemma inv_sum_scales {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ)
    (r : Fin n → E3) (hsep : IsSeparated r δ) (I : Fin n)
    (hcount : ∀ s : ℝ, δ ≤ s →
      ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ s)).card : ℝ) ≤ (3 * s / δ) ^ d) (K : ℕ) :
    ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤
      (1 / δ) * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := by
  set A := Finset.univ.filter (fun J => J ≠ I) with hA
  have hAδ : ∀ J ∈ A, δ ≤ ‖r I - r J‖ := by
    intro J hJ
    have hJI : J ≠ I := (Finset.mem_filter.mp hJ).2
    exact hsep I J (Ne.symm hJI)
  calc ∑ J ∈ A, 1 / ‖r I - r J‖
      ≤ ∑ J ∈ A, (∑ k ∈ Finset.range K,
          (if ‖r I - r J‖ < 2 ^ (k + 1) * δ then 1 / (2 ^ k * δ) else 0) + 1 / (2 ^ K * δ)) :=
        Finset.sum_le_sum (fun J hJ => inv_le_scales δ hδ _ (hAδ J hJ) K)
    _ = ∑ k ∈ Finset.range K, ((A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ)).card : ℝ) *
          (1 / (2 ^ k * δ)) + (A.card : ℝ) * (1 / (2 ^ K * δ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, ((6:ℝ) * 2 ^ k) ^ d * (1 / (2 ^ k * δ)) +
          (n : ℝ) * (1 / (2 ^ K * δ)) := by
        gcongr with k hk
        · have hsub : A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ) ⊆
              Finset.univ.filter (fun J => ‖r I - r J‖ ≤ 2 ^ (k + 1) * δ) := by
            intro J hJ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
            exact hJ.2.le
          have hcard : ((A.filter (fun J => ‖r I - r J‖ < 2 ^ (k + 1) * δ)).card : ℝ) ≤
              ((Finset.univ.filter (fun J => ‖r I - r J‖ ≤ 2 ^ (k + 1) * δ)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have h := hcard.trans (hcount (2 ^ (k + 1) * δ)
            (by
              have : (1:ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
              nlinarith))
          have e : 3 * (2 ^ (k + 1) * δ) / δ = 6 * 2 ^ k := by
            field_simp
            ring
          rw [e] at h
          exact h
        · have : A.card ≤ n := by
            calc A.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = n := by simp
          exact_mod_cast this
    _ = (1 / δ) * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun k _ => ?_)
          have hd' : ((2:ℝ) ^ k) ^ d = 2 ^ k * ((2:ℝ) ^ (d - 1)) ^ k := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
          rw [mul_pow, hd']
          field_simp
        · field_simp

private lemma geom_le_aux (q : ℝ) (hq : 2 ≤ q) (K : ℕ) : ∑ k ∈ Finset.range K, q ^ k ≤ q ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 0 ≤ q ^ K := by positivity
    nlinarith

private lemma part13 (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → E3,
      IsSeparated r δ → IsDimConfig d r → ∀ I : Fin n,
        ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C * gd d n := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- d = 1
    have hd1' : d = 1 := by omega
    subst hd1'
    refine ⟨13 / (δ * Real.log 2), by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity, ?_⟩
    intro n hn r hsep hdim I
    have hcnt := count_E3 _ δ hδ r hsep hdim I
    have hgd : gd 1 n = Real.log n := by simp [gd]
    rw [hgd]
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · -- n = 1: the sum is empty
      have hn1' : n = 1 := by omega
      subst hn1'
      have hempty : Finset.univ.filter (fun J : Fin 1 => J ≠ I) = ∅ := by
        ext J
        simp [Fin.eq_zero J, Fin.eq_zero I]
      rw [hempty, Finset.sum_empty]
      simp
    · have hn0 : (0:ℝ) < n := by positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogn : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      set K := ⌈Real.logb 2 n⌉₊ with hK
      have hlb : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
      have hK1 : (n : ℝ) ≤ 2 ^ K := by
        have h1 : Real.logb 2 n ≤ K := Nat.le_ceil _
        have h2 : (2:ℝ) ^ (Real.logb 2 n) ≤ (2:ℝ) ^ (K : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hn0, Real.rpow_natCast] at h2
      have hK2 : (K : ℝ) < Real.logb 2 n + 1 := Nat.ceil_lt_add_one hlb
      have h := inv_sum_scales hd δ hδ r hsep I hcnt K
      simp only [Nat.sub_self, pow_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, pow_one] at h
      have hfrac : (n : ℝ) / 2 ^ K ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hK1
      have hlogb : Real.logb 2 n = Real.log n / Real.log 2 := rfl
      have hbound : 6 * (K : ℝ) + n / 2 ^ K ≤ 13 / Real.log 2 * Real.log n := by
        have h1 : 6 * (K : ℝ) ≤ 6 * (Real.log n / Real.log 2 + 1) := by
          rw [← hlogb]
          linarith
        have h2 : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          linarith
        have h3 : 13 / Real.log 2 * Real.log n = 13 * (Real.log n / Real.log 2) := by ring
        rw [h3]
        linarith
      calc ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖
          ≤ 1 / δ * (6 * (K : ℝ) + n / 2 ^ K) := h
        _ ≤ 1 / δ * (13 / Real.log 2 * Real.log n) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 13 / (δ * Real.log 2) * Real.log n := by
            field_simp
  · -- d ≥ 2
    refine ⟨((6:ℝ) ^ d * 2 ^ (d - 1) + 1) / δ, by positivity, ?_⟩
    intro n hn r hsep hdim I
    have hcnt := count_E3 _ δ hδ r hsep hdim I
    have hdne : d ≠ 1 := by omega
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    set x : ℝ := (n : ℝ) ^ (1 / (d : ℝ)) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
    have hx0 : 0 < x := by linarith
    have hxd : x ^ d = n := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, one_div_mul_cancel hdpos.ne',
        Real.rpow_one]
    have hgd : gd d n = x ^ (d - 1) := by
      simp only [gd, hdne, if_false]
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp
    rw [hgd]
    set K := ⌈Real.logb 2 x⌉₊ with hK
    have hlb : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
    have hK1 : x ≤ 2 ^ K := by
      have h1 : Real.logb 2 x ≤ K := Nat.le_ceil _
      have h2 : (2:ℝ) ^ (Real.logb 2 x) ≤ (2:ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hx0, Real.rpow_natCast] at h2
    have hK2 : (2:ℝ) ^ K < 2 * x := by
      have h1 : (K : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hlb
      have h2 : (2:ℝ) ^ (K : ℝ) < (2:ℝ) ^ (Real.logb 2 x + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      rwa [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0,
        Real.rpow_one, mul_comm] at h2
    have h := inv_sum_scales hd δ hδ r hsep I hcnt K
    have hq : (2:ℝ) ≤ (2:ℝ) ^ (d - 1) := by
      have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ d - 1 by omega)
      simpa using this
    have hgeom := geom_le_aux ((2:ℝ) ^ (d - 1)) hq K
    have hpowK : ((2:ℝ) ^ (d - 1)) ^ K ≤ 2 ^ (d - 1) * x ^ (d - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hK2.le _
    have hfrac : (n : ℝ) / 2 ^ K ≤ x ^ (d - 1) := by
      rw [div_le_iff₀ (by positivity), ← hxd]
      have e : x ^ d = x ^ (d - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [e]
      exact mul_le_mul_of_nonneg_left hK1 (by positivity)
    calc ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖
        ≤ 1 / δ * ((6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k + n / 2 ^ K) := h
      _ ≤ 1 / δ * ((6:ℝ) ^ d * (2 ^ (d - 1) * x ^ (d - 1)) + x ^ (d - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : (6:ℝ) ^ d * ∑ k ∈ Finset.range K, ((2:ℝ) ^ (d - 1)) ^ k ≤
              (6:ℝ) ^ d * (2 ^ (d - 1) * x ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left (hgeom.trans hpowK) (by positivity)
          linarith
      _ = ((6:ℝ) ^ d * 2 ^ (d - 1) + 1) / δ * x ^ (d - 1) := by
          field_simp


private lemma gd_ge_log2 (d n : ℕ) (hd1 : 1 ≤ d) (hn1 : 1 ≤ n) (hn2 : d = 1 → 2 ≤ n) :
    Real.log 2 ≤ gd d n := by
  unfold gd
  split_ifs with h
  · have := hn2 h
    exact Real.log_le_log (by norm_num) (by exact_mod_cast this)
  · have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd1
    have h1 : (1:ℝ) ≤ (n:ℝ) ^ (((d:ℝ) - 1) / d) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (div_nonneg (by linarith) (by linarith))
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    linarith

private lemma sum_inv_max (d : ℕ) (δ : ℝ) (hδ : 0 < δ) (C13 : ℝ)
    (h13 : ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → E3, IsSeparated r δ → IsDimConfig d r →
      ∀ I : Fin n, ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C13 * gd d n)
    (n : ℕ) (hn1 : 1 ≤ n) (r : Fin n → E3) (hsep : IsSeparated r δ) (hdim : IsDimConfig d r)
    (P : Fin n) :
    ∑ I : Fin n, 1 / max 1 ‖r I - r P‖ ≤ 1 + C13 * gd d n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
  have hfirst : 1 / max 1 ‖r P - r P‖ = 1 := by simp
  rw [hfirst]
  have hset : Finset.univ.erase P = Finset.univ.filter (fun J => J ≠ P) := by
    ext J
    simp
  have hle : ∑ I ∈ Finset.univ.erase P, 1 / max 1 ‖r I - r P‖ ≤
      ∑ J ∈ Finset.univ.filter (fun J => J ≠ P), 1 / ‖r P - r J‖ := by
    rw [hset]
    apply Finset.sum_le_sum
    intro J hJ
    have hJne : J ≠ P := (Finset.mem_filter.mp hJ).2
    have hpos : 0 < ‖r P - r J‖ := lt_of_lt_of_le hδ (hsep P J (Ne.symm hJne))
    rw [norm_sub_rev (r J) (r P)]
    exact one_div_le_one_div_of_le hpos (le_max_right _ _)
  have h13' := h13 n hn1 r hsep hdim P
  linarith

private lemma tsum_bound {n L : ℕ} (r : Fin n → E3) (χ : Fin n × Fin L → E3 → ℝ) (ζ c₂ : ℝ)
    (hc₂ : 0 ≤ c₂)
    (htwo : ∀ p q s t : Fin n × Fin L, |twoElectron χ p q s t| ≤
      c₂ * (1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1)) *
        Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖)))
    (hζ : 0 < ζ) (p q : Fin n × Fin L) :
    |∑ t : Fin n × Fin L, twoElectron χ p t t q| ≤
      c₂ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
        ((L : ℝ) * ∑ I : Fin n, 1 / max 1 ‖r I - r p.1‖) := by
  set E := Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) with hE
  calc |∑ t, twoElectron χ p t t q| ≤ ∑ t, |twoElectron χ p t t q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin n × Fin L, c₂ * E * (1 / max 1 ‖r t.1 - r p.1‖) := by
        apply Finset.sum_le_sum
        intro t _
        have h := htwo p t t q
        have hM : ‖r t.1 - r p.1‖ ≤ maxPairDist r p.1 t.1 t.1 q.1 := by
          unfold maxPairDist
          rw [norm_sub_rev]
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        have hinv : 1 / max 1 (maxPairDist r p.1 t.1 t.1 q.1) ≤ 1 / max 1 ‖r t.1 - r p.1‖ :=
          one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl hM)
        have hexp : Real.exp (-(ζ / 2) * (‖r p.1 - r t.1‖ + ‖r t.1 - r q.1‖)) ≤ E := by
          rw [hE]
          apply Real.exp_le_exp.mpr
          have := norm_sub_le_norm_sub_add_norm_sub (r p.1) (r t.1) (r q.1)
          nlinarith
        calc |twoElectron χ p t t q|
            ≤ c₂ * (1 / max 1 (maxPairDist r p.1 t.1 t.1 q.1)) *
                Real.exp (-(ζ / 2) * (‖r p.1 - r t.1‖ + ‖r t.1 - r q.1‖)) := h
          _ ≤ c₂ * (1 / max 1 ‖r t.1 - r p.1‖) * E := by
              apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_left hinv hc₂
          _ = c₂ * E * (1 / max 1 ‖r t.1 - r p.1‖) := by ring
    _ = c₂ * E * ((L : ℝ) * ∑ I : Fin n, 1 / max 1 ‖r I - r p.1‖) := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Final arithmetic for the one-electron bound. -/
private lemma one_arith (X Y S A₁ A₂ A₃ C13 g E : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA₃ : 0 ≤ A₃) (hC : 0 ≤ C13) (hE : 0 ≤ E) (hlog : Real.log 2 ≤ g)
    (hX : |X| ≤ 2 * A₁ * E) (hY : |Y| ≤ A₂ * E * (1 + C13 * g))
    (hS : |S| ≤ 2 * A₃ * E * (1 + C13 * g)) :
    |1 / 2 * X + Y - 1 / 2 * S| ≤
      ((A₁ + A₂ + A₃) / Real.log 2 + (A₂ + A₃) * C13 + 1) * E * g := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg0 : 0 < g := lt_of_lt_of_le hlog2 hlog
  have key : |1 / 2 * X + Y - 1 / 2 * S| ≤ 1 / 2 * |X| + |Y| + 1 / 2 * |S| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le X, le_abs_self X, neg_abs_le Y, le_abs_self Y,
      neg_abs_le S, le_abs_self S]
  have hfin : A₁ + A₂ + A₃ ≤ (A₁ + A₂ + A₃) / Real.log 2 * g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    nlinarith
  have h1 : 1 / 2 * |X| + |Y| + 1 / 2 * |S| ≤
      E * ((A₁ + A₂ + A₃) + (A₂ + A₃) * C13 * g) := by nlinarith
  have h2 : E * ((A₁ + A₂ + A₃) + (A₂ + A₃) * C13 * g) ≤
      E * (((A₁ + A₂ + A₃) / Real.log 2 + (A₂ + A₃) * C13 + 1) * g) := by
    apply mul_le_mul_of_nonneg_left _ hE
    nlinarith
  calc |1 / 2 * X + Y - 1 / 2 * S| ≤ 1 / 2 * |X| + |Y| + 1 / 2 * |S| := key
    _ ≤ E * (((A₁ + A₂ + A₃) / Real.log 2 + (A₂ + A₃) * C13 + 1) * g) := h1.trans h2
    _ = _ := by ring

private noncomputable def cA1 (β ζ : ℝ) : ℝ := β ^ 2 * ζ ^ 2 * (8 * Real.pi / (ζ / 2) ^ 3) / 2
private noncomputable def cA2 (β ζ : ℝ) (Zmax : ℕ) : ℝ := β ^ 2 * (Zmax : ℝ) * KN (ζ / 2)
private noncomputable def cA3 (β ζ : ℝ) (L : ℕ) : ℝ := β ^ 4 * KN (ζ / 2) ^ 2 * (L : ℝ) / 2

private lemma one_bound (d : ℕ) (hd1 : 1 ≤ d) (L : ℕ) (β ζ δ : ℝ) (hβ : 0 < β) (hζ : 0 < ζ)
    (hδ : 0 < δ) (Zmax : ℕ) (C13 : ℝ) (hC13 : 0 < C13)
    (h13 : ∀ (n : ℕ), 1 ≤ n → ∀ r : Fin n → E3, IsSeparated r δ → IsDimConfig d r →
      ∀ I : Fin n, ∑ J ∈ Finset.univ.filter (fun J => J ≠ I), 1 / ‖r I - r J‖ ≤ C13 * gd d n)
    (n : ℕ) (r : Fin n → E3) (Z : Fin n → ℕ) (χ : Fin n × Fin L → E3 → ℝ)
    (hsep : IsSeparated r δ) (hdim : IsDimConfig d r) (hZ : ∀ I, Z I ≤ Zmax)
    (hdec : ∀ I i, HasDecay (χ (I, i)) (r I) β ζ)
    (hpt : ∀ p x, x ≠ r p.1 → |χ p x| ≤ β * Real.exp (-ζ * ‖x - r p.1‖))
    (p q : Fin n × Fin L) (hn2 : d = 1 → 2 ≤ n) :
    |oneElectron r Z χ p q| ≤
      ((cA1 β ζ + cA2 β ζ Zmax + cA3 β ζ L) / Real.log 2 +
        (cA2 β ζ Zmax + cA3 β ζ L) * C13 + 1) *
        Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * gd d n := by
  have hζ2 : 0 < ζ / 2 := by positivity
  have hKpos : 0 < KN (ζ / 2) := KN_pos _ hζ2
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact Fin.elim0 p.1
    · exact h
  have hglog := gd_ge_log2 d n hd1 hn1 hn2
  have hsumI := sum_inv_max d δ hδ C13 h13 n hn1 r hsep hdim p.1
  have htwo : ∀ p q s t : Fin n × Fin L, |twoElectron χ p q s t| ≤
      β ^ 4 * KN (ζ / 2) ^ 2 * (1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1)) *
        Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖)) :=
    fun p q s t => two_bound β ζ hβ hζ r χ hpt p q s t
  have hts := tsum_bound r χ ζ (β ^ 4 * KN (ζ / 2) ^ 2) (by positivity) htwo hζ p q
  have hkin := kin_bound β ζ hβ hζ (χ p) (χ q) (r p.1) (r q.1) (hdec p.1 p.2) (hdec q.1 q.2)
  have hnuc := nuc_bound β ζ hβ hζ r Z Zmax hZ (χ p) (χ q) (r p.1) (r q.1) (hpt p) (hpt q)
  have hsumK : ∑ I, KN (ζ / 2) / max 1 ‖r I - r p.1‖ =
      KN (ζ / 2) * ∑ I : Fin n, 1 / max 1 ‖r I - r p.1‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    ring
  rw [hsumK] at hnuc
  have hE0 : 0 ≤ Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) := (Real.exp_pos _).le
  unfold oneElectron
  apply one_arith _ _ _ (cA1 β ζ) (cA2 β ζ Zmax) (cA3 β ζ L) C13 (gd d n) _
    (by unfold cA1; positivity) (by unfold cA2; positivity) (by unfold cA3; positivity)
    hC13.le hE0 hglog
  · unfold cA1
    linarith [hkin]
  · calc _ ≤ β ^ 2 * Zmax * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
          (KN (ζ / 2) * ∑ I : Fin n, 1 / max 1 ‖r I - r p.1‖) := hnuc
      _ ≤ β ^ 2 * Zmax * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * (KN (ζ / 2) * (1 + C13 * gd d n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsumI hKpos.le
      _ = _ := by unfold cA2; ring
  · calc _ ≤ β ^ 4 * KN (ζ / 2) ^ 2 * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
          ((L : ℝ) * ∑ I : Fin n, 1 / max 1 ‖r I - r p.1‖) := hts
      _ ≤ β ^ 4 * KN (ζ / 2) ^ 2 * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) *
          ((L : ℝ) * (1 + C13 * gd d n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsumI (by positivity)
      _ = _ := by unfold cA3; ring

theorem solution (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (L : ℕ) (hL : 1 ≤ L) (β ζ δ : ℝ)
    (hβ : 0 < β) (hζ : 0 < ζ) (hδ : 0 < δ) (Zmax : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ) (r : Fin n → E3) (Z : Fin n → ℕ) (χ : Fin n × Fin L → E3 → ℝ),
        IsSeparated r δ → IsDimConfig d r →
        (∀ I, 1 ≤ Z I ∧ Z I ≤ Zmax) →
        (∀ p, MemLp (χ p) 2) → (∀ p, ∫ x, χ p x ^ 2 = 1) →
        (∀ I i, HasDecay (χ (I, i)) (r I) β ζ) →
        (∀ p q : Fin n × Fin L, (d = 1 → 2 ≤ n) →
          |oneElectron r Z χ p q| ≤
            c₁ * Real.exp (-(ζ / 2) * ‖r p.1 - r q.1‖) * gd d n) ∧
        (∀ p q s t : Fin n × Fin L,
          |twoElectron χ p q s t| ≤
            c₂ * (1 / max 1 (maxPairDist r p.1 q.1 s.1 t.1)) *
              Real.exp (-(ζ / 2) * (‖r p.1 - r q.1‖ + ‖r s.1 - r t.1‖))) := by
  obtain ⟨C13, hC13, h13⟩ := part13 d hd1 δ hδ
  have hζ2 : 0 < ζ / 2 := by positivity
  have hKpos : 0 < KN (ζ / 2) := KN_pos _ hζ2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : 0 ≤ cA1 β ζ := by unfold cA1; positivity
  have hA2 : 0 ≤ cA2 β ζ Zmax := by unfold cA2; positivity
  have hA3 : 0 ≤ cA3 β ζ L := by unfold cA3; positivity
  refine ⟨(cA1 β ζ + cA2 β ζ Zmax + cA3 β ζ L) / Real.log 2 +
      (cA2 β ζ Zmax + cA3 β ζ L) * C13 + 1, β ^ 4 * KN (ζ / 2) ^ 2, by positivity,
      by positivity, ?_⟩
  intro n r Z χ hsep hdim hZ hL2 hnorm hdec
  have hpt : ∀ p x, x ≠ r p.1 → |χ p x| ≤ β * Real.exp (-ζ * ‖x - r p.1‖) := by
    intro p x hx
    exact endmatter_pointwise_decay (r p.1) β ζ hβ hζ (χ p) (hL2 p) (hdec p.1 p.2) x hx
  refine ⟨fun p q hn2 => one_bound d hd1 L β ζ δ hβ hζ hδ Zmax C13 hC13 h13 n r Z χ hsep hdim
    (fun I => (hZ I).2) hdec hpt p q hn2, fun p q s t => two_bound β ζ hβ hζ r χ hpt p q s t⟩
