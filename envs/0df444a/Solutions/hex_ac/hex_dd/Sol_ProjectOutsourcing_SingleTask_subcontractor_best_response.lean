-- Prove2me | solution 1 for ProjectOutsourcing.SingleTask.subcontractor_best_response
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:32:14.593754+00:00
-- url     : https://prove2.me/submissions/abdc4acc-8e1b-42d0-bdb0-751f18459835

import Mathlib
import Definitions.hex_82.hex_0f.Def_ProjectOutsourcing_SingleTask_Setting

namespace ProjectOutsourcing.SingleTask

open MeasureTheory Set

lemma mu_zero (M : Model) (hM : M.Valid) : M.μ {0} = 0 := by
  have := hM.hasPdf
  exact this (by simp)

lemma mu_Iic_zero (M : Model) (hM : M.Valid) : M.μ (Set.Iic 0) = 0 := by
  have : Set.Iic (0:ℝ) = Set.Iio 0 ∪ {0} := by
    ext x; simp [le_iff_lt_or_eq]
  rw [this]
  exact measure_union_null hM.nonneg (mu_zero M hM)

lemma ae_pos (M : Model) (hM : M.Valid) : ∀ᵐ z ∂M.μ, 0 < z := by
  rw [ae_iff]
  have e : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext; simp
  rw [e]; exact mu_Iic_zero M hM

lemma F_zero (M : Model) (hM : M.Valid) : M.F 0 = 0 := by
  simp [Model.F, mu_Iic_zero M hM]

lemma F_neg (M : Model) (hM : M.Valid) {x : ℝ} (hx : x ≤ 0) : M.F x = 0 := by
  have h1 : M.μ (Set.Iic x) ≤ M.μ (Set.Iic 0) := measure_mono (Iic_subset_Iic.2 hx)
  rw [mu_Iic_zero M hM] at h1
  simp [Model.F, le_antisymm h1 bot_le]

lemma F_mono (M : Model) (hM : M.Valid) : Monotone M.F := by
  have := hM.isProb
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 hab))

lemma F_meas (M : Model) (hM : M.Valid) : Measurable M.F := (F_mono M hM).measurable

lemma F_le_one (M : Model) (hM : M.Valid) (x : ℝ) : M.F x ≤ 1 := by
  have := hM.isProb
  unfold Model.F
  have := prob_le_one (μ := M.μ) (s := Set.Iic x)
  have h := ENNReal.toReal_mono (by simp) this
  simpa using h

lemma F_nonneg (M : Model) (x : ℝ) : 0 ≤ M.F x := ENNReal.toReal_nonneg

lemma F_concave (M : Model) (hM : M.Valid) : ConcaveOn ℝ (Ici 0) M.F := hM.assumption1.concaveOn

lemma disc_eq (M : Model) (hM : M.Valid) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    disc M s r = ∫ u in Ioi (0:ℝ), s * Real.exp (-s * u) * M.F (r * u) := by
  have := hM.isProb
  set ν : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hν
  let g : ℝ → ℝ → ℝ := fun u z => if z ≤ r * u then s * Real.exp (-s * u) else 0
  have hg_int : Integrable (Function.uncurry g) (ν.prod M.μ) := by
    have hb : Integrable (fun u : ℝ => s * Real.exp (-s * u)) ν := by
      have := (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s
      exact this
    have hb2 : Integrable (fun p : ℝ × ℝ => s * Real.exp (-s * p.1)) (ν.prod M.μ) :=
      hb.comp_fst M.μ
    refine hb2.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have : Measurable (fun p : ℝ × ℝ => if p.2 ≤ r * p.1 then s * Real.exp (-s * p.1) else 0) := by
        refine Measurable.ite (measurableSet_le measurable_snd (measurable_const.mul measurable_fst)) ?_ measurable_const
        fun_prop
      exact this
    · refine Filter.Eventually.of_forall fun p => ?_
      simp only [Function.uncurry, g]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      · simp only [norm_zero]; positivity
  have hswap := integral_integral_swap hg_int
  have h1 : ∀ u, ∫ z, g u z ∂M.μ = s * Real.exp (-s * u) * M.F (r * u) := by
    intro u
    have : (fun z => g u z) = (Iic (r * u)).indicator (fun _ => s * Real.exp (-s * u)) := by
      ext z; simp [g, Set.indicator]
    simp only [this]
    rw [integral_indicator_const _ measurableSet_Iic]
    simp [Model.F, Measure.real, mul_comm]
  have h2 : ∀ᵐ z ∂M.μ, ∫ u, g u z ∂ν = Real.exp (-(s * z / r)) := by
    filter_upwards [ae_pos M hM] with z hz
    have hzr : 0 < z / r := div_pos hz hr
    have : (fun u => g u z) = (Ici (z / r)).indicator (fun u => s * Real.exp (-s * u)) := by
      ext u
      have hiff : z / r ≤ u ↔ z ≤ r * u := by rw [div_le_iff₀ hr, mul_comm]
      simp only [g, Set.indicator, mem_Ici, hiff]
    simp only [this]
    rw [hν, integral_indicator measurableSet_Ici]
    have e : (volume.restrict (Ioi (0:ℝ))).restrict (Ici (z / r)) = volume.restrict (Ici (z / r)) := by
      rw [Measure.restrict_restrict measurableSet_Ici]
      congr 1
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, lt_of_lt_of_le hzr h⟩
    rw [e, integral_Ici_eq_integral_Ioi, integral_const_mul]
    have h3 := integral_exp_mul_Ioi (a := -s) (by linarith) (z / r)
    rw [h3]
    have : -s * (z / r) = -(s * z / r) := by ring
    rw [this]
    field_simp
  unfold disc
  rw [if_pos hr]
  calc ∫ z, Real.exp (-(s * z / r)) ∂M.μ = ∫ z, ∫ u, g u z ∂ν ∂M.μ :=
        integral_congr_ae (h2.mono fun z hz => hz.symm)
    _ = ∫ u, ∫ z, g u z ∂M.μ ∂ν := hswap.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun u => h1 u)

lemma disc_nonpos_arg (M : Model) {s r : ℝ} (hr : r ≤ 0) : disc M s r = 0 := by
  unfold disc; rw [if_neg (not_lt.2 hr)]

lemma G_int (M : Model) (hM : M.Valid) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    IntegrableOn (fun u => s * Real.exp (-s * u) * M.F (r * u)) (Ioi (0:ℝ)) := by
  have hb : IntegrableOn (fun u : ℝ => s * Real.exp (-s * u)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul s
  refine hb.mono' ?_ ?_
  · have : Measurable (fun u : ℝ => s * Real.exp (-s * u) * M.F (r * u)) := by
      have := F_meas M hM
      fun_prop
    exact this.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    have h0 := F_nonneg M (r * u)
    have h1 := F_le_one M hM (r * u)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 0 < s * Real.exp (-s * u) := by positivity
    nlinarith

lemma disc_eq_G (M : Model) (hM : M.Valid) {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    disc M s r = ∫ u in Ioi (0:ℝ), s * Real.exp (-s * u) * M.F (r * u) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [disc_nonpos_arg M le_rfl]
    simp [F_zero M hM]
  · exact disc_eq M hM hs h

lemma disc_concave (M : Model) (hM : M.Valid) {s : ℝ} (hs : 0 < s) :
    ConcaveOn ℝ (Ici 0) (disc M s) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0:ℝ) ≤ x := hx
  have hy' : (0:ℝ) ≤ y := hy
  have hz : 0 ≤ a • x + b • y := by simp only [smul_eq_mul]; positivity
  rw [disc_eq_G M hM hs hz, disc_eq_G M hM hs hx', disc_eq_G M hM hs hy']
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((G_int M hM hs x).const_mul a) ((G_int M hM hs y).const_mul b)]
  refine setIntegral_mono_on ((G_int M hM hs x).const_mul a |>.add ((G_int M hM hs y).const_mul b))
    (G_int M hM hs _) measurableSet_Ioi fun u hu => ?_
  have hu' : (0:ℝ) < u := hu
  have hF := (F_concave M hM)
  have := hF.2 (x := x * u) (y := y * u) (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) ha hb hab
  simp only [smul_eq_mul] at this
  have hw : 0 < s * Real.exp (-s * u) := by positivity
  have e : (a * x + b * y) * u = a * (x * u) + b * (y * u) := by ring
  rw [e]
  have e2 : x * u = x * u := rfl
  calc a * (s * Real.exp (-s * u) * M.F (x * u)) + b * (s * Real.exp (-s * u) * M.F (y * u))
      = s * Real.exp (-s * u) * (a * M.F (x * u) + b * M.F (y * u)) := by ring
    _ ≤ _ := by exact mul_le_mul_of_nonneg_left this hw.le

lemma exp_int (M : Model) (hM : M.Valid) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Integrable (fun z => Real.exp (-(s * z / r))) M.μ := by
  have := hM.isProb
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_pos M hM] with z hz
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.2
  have : 0 < s * z / r := by positivity
  linarith

lemma disc_pos (M : Model) (hM : M.Valid) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    0 < disc M s r := by
  have := hM.isProb
  unfold disc; rw [if_pos hr]
  exact integral_exp_pos (exp_int M hM hs hr)

lemma disc_hasDerivAt (M : Model) (hM : M.Valid) {s r0 : ℝ} (hs : 0 < s) (hr0 : 0 < r0) :
    ∃ d, HasDerivAt (disc M s) d r0 := by
  have hev : ∀ᶠ r in nhds r0, disc M s r = ∫ z, Real.exp (-(s * z / r)) ∂M.μ := by
    filter_upwards [Ioi_mem_nhds hr0] with r hr
    have hr' : 0 < r := hr
    unfold disc; rw [if_pos hr']
  let F' : ℝ → ℝ → ℝ := fun r z => Real.exp (-(s * z / r)) * (s * z * (r ^ 2)⁻¹)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M.μ)
    (F := fun r z => Real.exp (-(s * z / r))) (F' := F') (x₀ := r0)
    (s := Metric.ball r0 (r0 / 2)) (Metric.ball_mem_nhds _ (by linarith))
    (hF_meas := Filter.Eventually.of_forall fun r => by fun_prop)
    (exp_int M hM hs hr0) (by fun_prop)
    (bound := fun z => s * |z| * (4 / r0 ^ 2)) ?_ ?_ ?_
  · exact ⟨_, (key.2).congr_of_eventuallyEq hev⟩
  · filter_upwards [ae_pos M hM] with z hz x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hx0 : r0 / 2 < x := by linarith
    have hxp : 0 < x := by linarith
    simp only [F']
    have h1 : Real.exp (-(s * z / x)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : 0 < s * z / x := by positivity
      linarith
    have h2 : (x ^ 2)⁻¹ ≤ 4 / r0 ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity),
      abs_of_pos hz]
    have hsz : 0 < s * z := by positivity
    calc Real.exp (-(s * z / x)) * (s * z * (x ^ 2)⁻¹) ≤ 1 * (s * z * (4 / r0 ^ 2)) := by
          apply mul_le_mul h1 _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_left h2 hsz.le
      _ = _ := by ring
  · have : Integrable (fun z : ℝ => z) M.μ := hM.integrable_id
    have := (this.norm.const_mul s).mul_const (4 / r0 ^ 2)
    simpa using this
  · refine Filter.Eventually.of_forall fun z x hx => ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hxp : 0 < x := by linarith
    have h1 : HasDerivAt (fun r : ℝ => r⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxp.ne'
    have h2 := (h1.const_mul (-(s * z))).exp
    have e : (fun r : ℝ => Real.exp (-(s * z / r))) = fun r => Real.exp (-(s * z) * r⁻¹) := by
      funext r; congr 1; ring
    rw [e]
    refine h2.congr_deriv ?_
    have : -(s * z / x) = -(s * z) * x⁻¹ := by ring
    simp only [F']
    rw [this]; ring

lemma discPay_zero (M : Model) (m : Form) (Ψ : ℝ × ℝ) : discPay M m Ψ 0 = upfront m Ψ.2 := by
  simp [discPay]

lemma subProfit_form (M : Model) (hM : M.Valid) (m : Form) (Ψ : ℝ × ℝ) (hΨ : Ψ ∈ params m) :
    ∃ s a K : ℝ, 0 < s ∧ 0 ≤ a ∧ a ≤ 1 ∧
      ∀ r, 0 ≤ r → subProfit M m Ψ r = Ψ.1 * disc M s r + K - a * M.c r := by
  have hP := hM.isProb
  have hα := hM.alpha_pos
  have e1 : ∀ (z r : ℝ), Real.exp (M.alpha * (z / r)) * Real.exp (-(M.alpha * z / r)) = 1 := by
    intro z r
    rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
  have hint : ∀ r, 0 < r → ∀ s, 0 < s → Integrable (fun z => Real.exp (-(s * z / r))) M.μ :=
    fun r hr s hs => exp_int M hM hs hr
  have hdisc : ∀ r s, 0 < r → disc M s r = ∫ z, Real.exp (-(s * z / r)) ∂M.μ := by
    intro r s hr; unfold disc; rw [if_pos hr]
  cases m
  · -- FP
    refine ⟨M.alpha, 1, 0, hα, zero_le_one, le_rfl, fun r hr => ?_⟩
    rcases hr.eq_or_lt with h | h
    · subst h; simp [subProfit, discPay_zero, upfront, disc_nonpos_arg M le_rfl, hM.c_zero]
    · simp only [subProfit, discPay, if_pos h, pay, hdisc r _ h]
      rw [integral_const_mul]; ring
  · -- TFplus
    refine ⟨M.alpha, 1, Ψ.2, hα, zero_le_one, le_rfl, fun r hr => ?_⟩
    rcases hr.eq_or_lt with h | h
    · subst h; simp [subProfit, discPay_zero, upfront, disc_nonpos_arg M le_rfl, hM.c_zero]
    · simp only [subProfit, discPay, if_pos h, pay, hdisc r _ h]
      have : ∀ z, (Ψ.1 + Ψ.2 * Real.exp (M.alpha * (z / r))) * Real.exp (-(M.alpha * z / r))
          = Ψ.1 * Real.exp (-(M.alpha * z / r)) + Ψ.2 := by
        intro z; rw [add_mul, mul_assoc, e1]; ring
      simp only [this]
      rw [integral_add ((hint r h _ hα).const_mul _) (integrable_const _), integral_const_mul]
      simp
  · -- TF
    refine ⟨M.alpha, 1, Ψ.2, hα, zero_le_one, le_rfl, fun r hr => ?_⟩
    rcases hr.eq_or_lt with h | h
    · subst h; simp [subProfit, discPay_zero, upfront, disc_nonpos_arg M le_rfl, hM.c_zero]
    · simp only [subProfit, discPay, if_pos h, pay, hdisc r _ h]
      have : ∀ z, (Ψ.1 + Ψ.2 * Real.exp (M.alpha * (z / r))) * Real.exp (-(M.alpha * z / r))
          = Ψ.1 * Real.exp (-(M.alpha * z / r)) + Ψ.2 := by
        intro z; rw [add_mul, mul_assoc, e1]; ring
      simp only [this]
      rw [integral_add ((hint r h _ hα).const_mul _) (integrable_const _), integral_const_mul]
      simp
  · -- TB
    have hβ : 0 ≤ Ψ.2 := hΨ
    have hs : 0 < M.alpha + Ψ.2 := by linarith
    refine ⟨M.alpha + Ψ.2, 1, 0, hs, zero_le_one, le_rfl, fun r hr => ?_⟩
    rcases hr.eq_or_lt with h | h
    · subst h; simp [subProfit, discPay_zero, upfront, disc_nonpos_arg M le_rfl, hM.c_zero]
    · simp only [subProfit, discPay, if_pos h, pay, hdisc r _ h]
      have : ∀ z, Ψ.1 * Real.exp (-(Ψ.2 * (z / r))) * Real.exp (-(M.alpha * z / r))
          = Ψ.1 * Real.exp (-((M.alpha + Ψ.2) * z / r)) := by
        intro z; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      simp only [this]
      rw [integral_const_mul]; ring
  · -- CS
    have hβ : Ψ.2 ∈ Icc (0:ℝ) 1 := hΨ
    refine ⟨M.alpha, 1 - Ψ.2, 0, hα, by linarith [hβ.2], by linarith [hβ.1], fun r hr => ?_⟩
    rcases hr.eq_or_lt with h | h
    · subst h; simp [subProfit, discPay_zero, upfront, disc_nonpos_arg M le_rfl, hM.c_zero]
    · simp only [subProfit, discPay, if_pos h, pay, hdisc r _ h]
      have : ∀ z, (Ψ.1 + Ψ.2 * M.C r (z / r) * Real.exp (M.alpha * (z / r))) *
          Real.exp (-(M.alpha * z / r))
          = Ψ.1 * Real.exp (-(M.alpha * z / r)) + Ψ.2 * M.C r (z / r) := by
        intro z; rw [add_mul, mul_assoc, mul_assoc, e1]; ring
      simp only [this]
      rw [integral_add ((hint r h _ hα).const_mul _) ((hM.cost_integrable r h).const_mul _),
        integral_const_mul, integral_const_mul, hM.cost_mean r h]
      ring
  · -- C+
    refine ⟨M.alpha, 0, 0, hα, le_rfl, zero_le_one, fun r hr => ?_⟩
    rcases hr.eq_or_lt with h | h
    · subst h; simp [subProfit, discPay_zero, upfront, disc_nonpos_arg M le_rfl, hM.c_zero]
    · simp only [subProfit, discPay, if_pos h, pay, hdisc r _ h]
      have : ∀ z, (Ψ.1 + M.C r (z / r) * Real.exp (M.alpha * (z / r))) *
          Real.exp (-(M.alpha * z / r))
          = Ψ.1 * Real.exp (-(M.alpha * z / r)) + M.C r (z / r) := by
        intro z; rw [add_mul, mul_assoc, e1]; ring
      simp only [this]
      rw [integral_add ((hint r h _ hα).const_mul _) (hM.cost_integrable r h),
        integral_const_mul, hM.cost_mean r h]
      ring

theorem subcontractor_best_response_aux (M : Model) (hM : M.Valid) (m : Form) (Ψ : ℝ × ℝ)
    (hΨ : Ψ ∈ params m) (hp : 0 ≤ Ψ.1) :
    ConcaveOn ℝ (Set.Ici 0) (subProfit M m Ψ) ∧
      ∀ r, 0 ≤ r → IsMaxOn (subProfit M m Ψ) (Set.Ici 0) r →
        HasDerivWithinAt (subProfit M m Ψ) 0 (Set.Ici 0) r := by
  obtain ⟨s, a, K, hs, ha0, ha1, hform⟩ := subProfit_form M hM m Ψ hΨ
  have hcv : ConvexOn ℝ (Ici 0) M.c := hM.c_strictConvex.convexOn
  have hconc : ConcaveOn ℝ (Ici 0) (fun r => Ψ.1 * disc M s r + K - a * M.c r) := by
    have h1 : ConcaveOn ℝ (Ici 0) (fun r => Ψ.1 • disc M s r) := (disc_concave M hM hs).smul hp
    have h2 : ConcaveOn ℝ (Ici 0) (fun _ : ℝ => K) := concaveOn_const K (convex_Ici 0)
    have h3 : ConvexOn ℝ (Ici 0) (fun r => a • M.c r) := hcv.smul ha0
    exact ConcaveOn.congr ((h1.add h2).sub h3) (fun r _ => by simp [smul_eq_mul])
  refine ⟨hconc.congr (fun r hr => (hform r hr).symm), ?_⟩
  intro r hr hmax
  rcases hr.eq_or_lt with h0 | hpos
  · subst h0
    have hform0 := hform
    have hc0 := hM.c_deriv_zero
    have hmono := hM.c_mono
    by_cases hp0 : Ψ.1 = 0
    · have h1 : HasDerivWithinAt (fun r => Ψ.1 * disc M s r + K - a * M.c r) 0 (Ici 0) 0 := by
        have := (hc0.const_mul a).const_sub K
        simp only [mul_zero, hp0, zero_mul, zero_add] at this ⊢
        simpa using this
      refine h1.congr (fun x hx => hform x hx) ?_
      exact hform 0 le_rfl
    · exfalso
      have hpp : 0 < Ψ.1 := lt_of_le_of_ne hp (Ne.symm hp0)
      have hd1 : 0 < disc M s 1 := disc_pos M hM hs one_pos
      set d1 := disc M s 1
      have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hc0
      have hset : Ici (0:ℝ) \ {0} = Ioi 0 := by
        ext x; simp [lt_iff_le_and_ne, eq_comm]
      rw [hset] at hslope
      have hε : 0 < Ψ.1 * d1 / 2 := by positivity
      have ev := hslope.eventually (gt_mem_nhds hε)
      have ev2 : ∀ᶠ x in nhdsWithin (0:ℝ) (Ioi 0), x < 1 := by
        apply nhdsWithin_le_nhds
        exact gt_mem_nhds one_pos
      obtain ⟨x, hx1, hx2, hx3⟩ := (ev.and (ev2.and self_mem_nhdsWithin)).exists
      have hxp : 0 < x := hx3
      rw [slope_def_field] at hx1
      simp only [sub_zero, hM.c_zero] at hx1
      have hcx : M.c x < Ψ.1 * d1 / 2 * x := by
        rw [div_lt_iff₀ hxp] at hx1; linarith
      have hcx0 : 0 ≤ M.c x := by
        have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hxp.le) hxp.le
        rwa [hM.c_zero] at this
      have hdc := (disc_concave M hM hs).2 (x := 1) (y := 0) (mem_Ici.2 zero_le_one) (mem_Ici.2 le_rfl)
        hxp.le (by linarith : 0 ≤ 1 - x) (by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, disc_nonpos_arg M (le_refl (0:ℝ))] at hdc
      have hmx := hmax (mem_Ici.2 hxp.le)
      simp only [mem_setOf_eq] at hmx
      rw [hform x hxp.le, hform 0 le_rfl, disc_nonpos_arg M (le_refl (0:ℝ)), hM.c_zero] at hmx
      have hax : a * M.c x ≤ M.c x := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hdc hpp.le]
  · obtain ⟨d, hd⟩ := disc_hasDerivAt M hM hs hpos
    have hc : HasDerivAt M.c (deriv M.c r) r :=
      ((hM.c_diff r (mem_Ici.2 hr)).differentiableAt (Ici_mem_nhds hpos)).hasDerivAt
    have hg : HasDerivAt (fun r => Ψ.1 * disc M s r + K - a * M.c r)
        (Ψ.1 * d - a * deriv M.c r) r := by
      exact ((hd.const_mul Ψ.1).add_const K).sub (hc.const_mul a)
    have hg2 : HasDerivAt (subProfit M m Ψ) (Ψ.1 * d - a * deriv M.c r) r := by
      refine hg.congr_of_eventuallyEq ?_
      filter_upwards [Ici_mem_nhds hpos] with x hx
      exact hform x hx
    have hloc : IsLocalMax (subProfit M m Ψ) r := hmax.isLocalMax (Ici_mem_nhds hpos)
    have := hloc.hasDerivAt_eq_zero hg2
    rw [this] at hg2
    exact hg2.hasDerivWithinAt

end ProjectOutsourcing.SingleTask

open ProjectOutsourcing.SingleTask in
theorem solution (M : Model) (hM : M.Valid) (m : Form) (Ψ : ℝ × ℝ)
    (hΨ : Ψ ∈ params m) (hp : 0 ≤ Ψ.1) :
    ConcaveOn ℝ (Set.Ici 0) (subProfit M m Ψ) ∧
      ∀ r, 0 ≤ r → IsMaxOn (subProfit M m Ψ) (Set.Ici 0) r →
        HasDerivWithinAt (subProfit M m Ψ) 0 (Set.Ici 0) r :=
  subcontractor_best_response_aux M hM m Ψ hΨ hp
