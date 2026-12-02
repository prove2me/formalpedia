-- Prove2me | solution 1 for AgnHalfMem.claim_A_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:43:56.25636+00:00
-- url     : https://prove2.me/submissions/388d77b1-4e41-4e03-83cd-a11f2f5cee33

import Mathlib
import Definitions.hex_ef.hex_37.Def_AgnHalfMem_Kfun

section
open MeasureTheory Set Filter Topology

namespace AgnHalfMem.Dev.A1

noncomputable def w (g : ℝ) : ℝ := Real.exp (-(1/2:ℝ) * g ^ 2)

noncomputable def F (t : ℝ) : ℝ := ∫ g in Ioi (0:ℝ), w g * Real.sin (t * g)

lemma w_int : Integrable w := integrable_exp_neg_mul_sq (by norm_num)

lemma gw_int : Integrable (fun g : ℝ => g * w g) := integrable_mul_exp_neg_mul_sq (by norm_num)

lemma w_pos (g : ℝ) : 0 < w g := Real.exp_pos _

lemma w_cont : Continuous w := by unfold w; fun_prop

lemma hasDerivAt_w (g : ℝ) : HasDerivAt w (-(g * w g)) g := by
  have h1 : HasDerivAt (fun g : ℝ => -(1/2:ℝ) * g ^ 2) (-(1/2:ℝ) * (2 * g)) g := by
    simpa using ((hasDerivAt_pow 2 g).const_mul (-(1/2:ℝ)))
  have := h1.exp
  unfold w
  convert this using 1
  ring

lemma w_tendsto : Tendsto w atTop (𝓝 0) := by
  unfold w
  refine Real.tendsto_exp_atBot.comp ?_
  have : Tendsto (fun g : ℝ => g ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  exact this.const_mul_atTop_of_neg (by norm_num)

lemma int_bdd {k h : ℝ → ℝ} (hk : Continuous k) (hb : ∀ g, |k g| ≤ 1) (hh : Integrable h) :
    Integrable (fun g => k g * h g) := by
  refine hh.norm.mono' (hk.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun g => ?_)
  rw [norm_mul]
  calc ‖k g‖ * ‖h g‖ ≤ 1 * ‖h g‖ := by gcongr; simpa using hb g
    _ = ‖h g‖ := one_mul _

lemma ibp (t : ℝ) : ∫ g in Ioi (0:ℝ), g * w g * Real.cos (t * g) = 1 - t * F t := by
  have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0:ℝ))
    (u := fun g => Real.cos (t * g)) (u' := fun g => -(Real.sin (t * g) * t))
    (v := fun g => -w g) (v' := fun g => g * w g) (a' := -1) (b' := 0)
    (fun g _ => by
      have := ((hasDerivAt_id g).const_mul t).cos
      simpa using this)
    (fun g _ => by have h := (hasDerivAt_w g).neg; rw [neg_neg] at h; exact h)
    (by
      have := int_bdd (k := fun g => Real.cos (t * g)) (by fun_prop)
        (fun g => Real.abs_cos_le_one _) gw_int
      exact this.integrableOn)
    (by
      have := int_bdd (k := fun g => Real.sin (t * g)) (by fun_prop)
        (fun g => Real.abs_sin_le_one _) w_int
      have := (this.const_mul t).integrableOn (s := Ioi (0:ℝ))
      refine this.congr_fun (fun g _ => ?_) measurableSet_Ioi
      simp [Pi.mul_apply]; ring)
    (by
      have hc : ContinuousAt (fun g => (fun g => Real.cos (t * g)) g * (fun g => -w g) g) 0 := by
        have : Continuous fun g : ℝ => Real.cos (t * g) * -w g := by
          have := w_cont; fun_prop
        exact this.continuousAt
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      rw [show (-1:ℝ) = Real.cos (t * 0) * -w 0 by simp [w]]
      exact this)
    (by
      have h0 := w_tendsto
      have : Tendsto (fun g : ℝ => Real.cos (t * g) * -w g) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun g => ?_) h0
        rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (w_pos g).le]
        calc |Real.cos (t * g)| * w g ≤ 1 * w g :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (w_pos g).le
          _ = w g := one_mul _
      exact this)
  have e1 : ∫ g in Ioi (0:ℝ), g * w g * Real.cos (t * g) =
      ∫ g in Ioi (0:ℝ), Real.cos (t * g) * (g * w g) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun g _ => by ring)
  have e2 : ∫ g in Ioi (0:ℝ), -(Real.sin (t * g) * t) * -w g = t * F t := by
    unfold F
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun g _ => by ring)
  rw [e1, key, e2]; simp

lemma hasDerivAt_F (t : ℝ) : HasDerivAt F (1 - t * F t) t := by
  rw [← ibp]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun t g => w g * Real.sin (t * g)) (F' := fun t g => g * w g * Real.cos (t * g))
    (x₀ := t) (s := Set.univ) (bound := fun g => g * w g)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun t => by
      exact (w_cont.aestronglyMeasurable.mul (by fun_prop : Continuous fun g : ℝ => Real.sin (t * g)).aestronglyMeasurable))
    (by
      have := int_bdd (k := fun g => Real.sin (t * g)) (by fun_prop) (fun g => Real.abs_sin_le_one _) w_int
      refine (this.integrableOn (s := Ioi (0:ℝ))).congr_fun (fun g _ => ?_) measurableSet_Ioi
      simp only [mul_comm])
    (by
      have := w_cont
      exact ((by fun_prop : Continuous fun g : ℝ => g * w g * Real.cos (t * g)) |>.aestronglyMeasurable))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun g hg => fun x _ => by
      have hg' : 0 < g := hg
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hg', abs_of_pos (w_pos g)]
      calc g * w g * |Real.cos (x * g)| ≤ g * w g * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by have := w_pos g; positivity)
        _ = g * w g := mul_one _)
    gw_int.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi fun g _ => fun x _ => by
      have h := (((hasDerivAt_id x).mul_const g).sin).const_mul (w g)
      simp only [id] at h
      have e : g * w g * Real.cos (x * g) = w g * (Real.cos (x * g) * (1 * g)) := by ring
      rw [e]; exact h)
  exact hd.2

lemma F_zero : F 0 = 0 := by simp [F]

lemma F_closed (t : ℝ) : F t = Real.exp (-(t^2/2)) * ∫ s in (0:ℝ)..t, Real.exp (s^2/2) := by
  have hE : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (x^2/2) * F x) (Real.exp (x^2/2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (x^2/2)) (Real.exp (x^2/2) * x) x := by
      have h : HasDerivAt (fun x : ℝ => x^2/2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      simpa using h.exp
    exact (h1.mul (hasDerivAt_F x)).congr_deriv (by ring)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun x => Real.exp (x^2/2) * F x) (f' := fun x => Real.exp (x^2/2))
    (fun x _ => hE x) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [F_zero, mul_zero, sub_zero] at this
  rw [this]
  rw [← mul_assoc, ← Real.exp_add]
  simp

lemma F_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F t := by
  rw [F_closed]
  exact mul_nonneg (Real.exp_pos _).le
    (intervalIntegral.integral_nonneg ht (fun _ _ => (Real.exp_pos _).le))

lemma F_lower {t : ℝ} (ht : 0 < t) : (1 - Real.exp (-(t^2))) / t ≤ F t := by
  rw [F_closed, ← intervalIntegral.integral_const_mul]
  have hint : ∫ s in (0:ℝ)..t, Real.exp (-(t * (t - s))) = (1 - Real.exp (-(t^2))) / t := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (f := fun s => Real.exp (-(t * (t - s))) / t) (f' := fun s => Real.exp (-(t * (t - s))))
      (fun s _ => by
        have h : HasDerivAt (fun s : ℝ => -(t * (t - s))) t s := by
          exact ((((hasDerivAt_id s).const_sub t).const_mul t).neg).congr_deriv (by simp)
        exact ((h.exp).div_const t).congr_deriv (by field_simp))
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [this]; simp; field_simp
  rw [← hint]
  apply intervalIntegral.integral_mono_on ht.le
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  · intro s hs
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hs.1, hs.2]

end AgnHalfMem.Dev.A1
end

section
open MeasureTheory ProbabilityTheory Set

namespace AgnHalfMem

lemma Dev.A1.Kform (t : ℝ) :
    Kfun t = (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Dev.A1.F t) := by
  have e1 : Kfun t = ∫ g, Real.sin (t * |g|) ∂(gaussianReal 0 1) := by
    unfold Kfun
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    rcases le_or_gt 0 g with h | h
    · simp [signB, sgn, h, abs_of_nonneg h]
    · have : ¬ (0 ≤ g) := not_le.2 h
      simp [signB, sgn, this, abs_of_neg h, Real.sin_neg]
  rw [e1, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e2 : ∀ g : ℝ, gaussianPDFReal 0 1 g • Real.sin (t * |g|) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Dev.A1.w |g| * Real.sin (t * |g|)) := by
    intro g
    simp only [gaussianPDFReal, Dev.A1.w, sq_abs, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [show -g ^ 2 / 2 = -(1/2:ℝ) * g ^ 2 by ring]
    ring
  simp_rw [e2]
  rw [integral_const_mul, integral_comp_abs (f := fun x => Dev.A1.w x * Real.sin (t * x))]
  rfl

theorem chk_claim_A_1 :
    (∀ t : ℝ, 0 ≤ t → Kfun t = ∫ g, Real.sin (t * |g|) ∂(gaussianReal 0 1)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ Kfun t) ∧
    (∀ t : ℝ, 4 ≤ t → 1 / (2 * t) ≤ Kfun t) := by
  have hint : ∀ t : ℝ, ∫ g, Real.sin (t * |g|) ∂(gaussianReal 0 1) = Kfun t := by
    intro t
    unfold Kfun
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    rcases le_or_gt 0 g with h | h
    · simp [signB, sgn, h, abs_of_nonneg h]
    · have : ¬ (0 ≤ g) := not_le.2 h
      simp [signB, sgn, this, abs_of_neg h, Real.sin_neg]
  refine ⟨fun t _ => (hint t).symm, fun t ht => ?_, fun t ht => ?_⟩
  · rw [Dev.A1.Kform]
    have := Dev.A1.F_nonneg ht
    positivity
  · rw [Dev.A1.Kform]
    have tpos : 0 < t := by linarith
    have hF := Dev.A1.F_lower tpos
    have hexp : Real.exp (-(t^2)) ≤ 1/17 := by
      have h1 : (17:ℝ) ≤ Real.exp (t^2) := by
        have := Real.add_one_le_exp (t^2); nlinarith
      rw [Real.exp_neg]
      have : 0 < Real.exp (t^2) := Real.exp_pos _
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    have hs : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [Real.pi_lt_d2]
    have hs0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hF2 : (16/17) / t ≤ Dev.A1.F t := by
      refine le_trans ?_ hF
      exact div_le_div_of_nonneg_right (by linarith) tpos.le
    rw [div_le_iff₀ (by positivity)]
    have : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Dev.A1.F t) * (2 * t) ≥ 1 := by
      have h3 : (16/17 : ℝ) ≤ Dev.A1.F t * t := by
        have := mul_le_mul_of_nonneg_right hF2 tpos.le
        rwa [div_mul_cancel₀ _ tpos.ne'] at this
      have : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Dev.A1.F t) * (2 * t)
          = 4 * (Dev.A1.F t * t) / Real.sqrt (2 * Real.pi) := by field_simp; ring
      rw [this, ge_iff_le, le_div_iff₀ hs0]
      nlinarith
    linarith

end AgnHalfMem
end

theorem solution : type_of% @AgnHalfMem.chk_claim_A_1 := @AgnHalfMem.chk_claim_A_1
