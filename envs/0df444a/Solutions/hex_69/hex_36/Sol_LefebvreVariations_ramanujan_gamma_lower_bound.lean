-- Prove2me | solution 1 for LefebvreVariations.ramanujan_gamma_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:04:14.526919+00:00
-- url     : https://prove2.me/submissions/397aafc6-2f50-47f8-9f26-9b9631b77de6

import Mathlib

set_option autoImplicit false

section RamanujanLowerHelpers

private noncomputable def P (θ x : ℝ) : ℝ := 8 * x ^ 3 + 4 * x ^ 2 + x + θ
private noncomputable def P' (x : ℝ) : ℝ := 24 * x ^ 2 + 8 * x + 1
private noncomputable def P'' (x : ℝ) : ℝ := 48 * x + 8

private noncomputable def g (θ x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1)) - Real.log (Real.sqrt Real.pi) - x * Real.log x + x -
    (1 / 6 : ℝ) * Real.log (P θ x)

private noncomputable def h (θ x : ℝ) : ℝ :=
  1 - x * Real.log (1 + 1 / x) - (1 / 6 : ℝ) * (Real.log (P θ (x + 1)) - Real.log (P θ x))

private noncomputable def h' (θ x : ℝ) : ℝ :=
  -Real.log (1 + 1 / x) + 1 / (x + 1) - (1 / 6 : ℝ) * (P' (x + 1) / P θ (x + 1) - P' x / P θ x)

private noncomputable def h'' (θ x : ℝ) : ℝ :=
  1 / (x * (x + 1)) - 1 / (x + 1) ^ 2 -
    (1 / 6 : ℝ) * ((P'' (x + 1) * P θ (x + 1) - P' (x + 1) ^ 2) / P θ (x + 1) ^ 2 -
      (P'' x * P θ x - P' x ^ 2) / P θ x ^ 2)

private lemma P_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) : 0 < P θ x := by
  dsimp [P]; positivity

private lemma g_succ_sub_g {θ x : ℝ} (hx : 0 < x) :
    g θ (x + 1) - g θ x = h θ x := by
  dsimp [g, h]
  have hx1 : 0 < x + 1 := by linarith
  have hG : Real.Gamma (x + 1 + 1) = (x + 1) * Real.Gamma (x + 1) := Real.Gamma_add_one hx1.ne'
  have hGp : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  have hlogG : Real.log (Real.Gamma (x + 1 + 1)) = Real.log (x + 1) + Real.log (Real.Gamma (x + 1)) := by
    rw [hG, Real.log_mul hx1.ne' hGp.ne']
  have hlog1 : Real.log (1 + 1 / x) = Real.log (x + 1) - Real.log x := by
    rw [show 1 + 1 / x = (x + 1) / x by field_simp [hx.ne'], Real.log_div hx1.ne' hx.ne']
  rw [hlogG, hlog1]
  ring

private lemma hasDerivAt_P (θ t : ℝ) : HasDerivAt (P θ) (P' t) t := by
  have ha : HasDerivAt (fun u : ℝ => 8 * u ^ 3) (8 * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul (8 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 4 * u ^ 2) (4 * (2 * t ^ 1)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (4 : ℝ)
  have h1 := ((ha.add hb).add (hasDerivAt_id t)).add_const θ
  exact h1.congr_deriv (by dsimp [P']; ring)

private lemma hasDerivAt_P' (t : ℝ) : HasDerivAt P' (P'' t) t := by
  have ha : HasDerivAt (fun u : ℝ => 24 * u ^ 2) (24 * (2 * t ^ 1)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (24 : ℝ)
  have hb : HasDerivAt (fun u : ℝ => 8 * u) (8 * 1) t := by
    simpa using (hasDerivAt_id t).const_mul (8 : ℝ)
  have h1 := (ha.add hb).add_const (1 : ℝ)
  exact h1.congr_deriv (by dsimp [P'']; ring)

private lemma hasDerivAt_h {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (h θ) (h' θ x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1x : 0 < 1 + 1 / x := by positivity
  have hP0 : P θ x ≠ 0 := (P_pos hθ hx).ne'
  have hP1 : P θ (x + 1) ≠ 0 := (P_pos hθ hx1).ne'
  have hd_inv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using (hasDerivAt_inv hx.ne')
  have hd1 : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(1 / x ^ 2)) x := hd_inv.const_add (1 : ℝ)
  have hd_log1 : HasDerivAt (fun t : ℝ => Real.log (1 + 1 / t)) (-(1 / x ^ 2) / (1 + 1 / x)) x :=
    hd1.log h1x.ne'
  have hd_xlog : HasDerivAt (fun t : ℝ => t * Real.log (1 + 1 / t))
      (1 * Real.log (1 + 1 / x) + x * (-(1 / x ^ 2) / (1 + 1 / x))) x :=
    (hasDerivAt_id x).mul hd_log1
  have hd_P1 : HasDerivAt (fun t : ℝ => P θ (t + 1)) (P' (x + 1)) x := by
    have := (hasDerivAt_P θ (x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa [Function.comp_def] using this
  have hd_all := (hd_xlog.const_sub (1 : ℝ)).sub
    (((hd_P1.log hP1).sub ((hasDerivAt_P θ x).log hP0)).const_mul (1 / 6 : ℝ))
  refine hd_all.congr_deriv ?_
  dsimp [h']
  field_simp [hx.ne', hx1.ne', hP0, hP1]
  ring

private lemma hasDerivAt_h' {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (h' θ) (h'' θ x) x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1x : 0 < 1 + 1 / x := by positivity
  have hP0 : P θ x ≠ 0 := (P_pos hθ hx).ne'
  have hP1 : P θ (x + 1) ≠ 0 := (P_pos hθ hx1).ne'
  have hd_inv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
    simpa [one_div] using (hasDerivAt_inv hx.ne')
  have hd1 : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(1 / x ^ 2)) x := hd_inv.const_add (1 : ℝ)
  have hd_log1 : HasDerivAt (fun t : ℝ => -Real.log (1 + 1 / t)) (-(-(1 / x ^ 2) / (1 + 1 / x))) x :=
    (hd1.log h1x.ne').neg
  have hd_inv1 : HasDerivAt (fun t : ℝ => 1 / (t + 1)) (-(1 / (x + 1) ^ 2)) x := by
    have := (hasDerivAt_inv hx1.ne').comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa [Function.comp_def, one_div] using this
  have hd_q0 : HasDerivAt (fun t : ℝ => P' t / P θ t) ((P'' x * P θ x - P' x * P' x) / P θ x ^ 2) x :=
    (hasDerivAt_P' x).div (hasDerivAt_P θ x) hP0
  have hd_P1 : HasDerivAt (fun t : ℝ => P θ (t + 1)) (P' (x + 1)) x := by
    have := (hasDerivAt_P θ (x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa [Function.comp_def] using this
  have hd_P'1 : HasDerivAt (fun t : ℝ => P' (t + 1)) (P'' (x + 1)) x := by
    have := (hasDerivAt_P' (x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa [Function.comp_def] using this
  have hd_q1 : HasDerivAt (fun t : ℝ => P' (t + 1) / P θ (t + 1))
      ((P'' (x + 1) * P θ (x + 1) - P' (x + 1) * P' (x + 1)) / P θ (x + 1) ^ 2) x :=
    hd_P'1.div hd_P1 hP1
  have hd_all := (hd_log1.add hd_inv1).sub ((hd_q1.sub hd_q0).const_mul (1 / 6 : ℝ))
  refine hd_all.congr_deriv ?_
  dsimp [h'']
  field_simp [hx.ne', hx1.ne', hP0, hP1]
  ring

private lemma h'_tendsto_zero {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (h' θ) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun x : ℝ => -Real.log (1 + 1 / x)) Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun x : ℝ => 1 + 1 / x) Filter.atTop (nhds 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).neg
  have h2 : Filter.Tendsto (fun x : ℝ => 1 / (x + 1)) Filter.atTop (nhds 0) :=
    (hinv.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)).congr
      (fun x => by simp [one_div])
  have hP_rat : Filter.Tendsto (fun x : ℝ => P' x / P θ x) Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun x : ℝ => 24 * x⁻¹ + 8 * x⁻¹ ^ 2 + x⁻¹ ^ 3) Filter.atTop (nhds 0) := by
      simpa using ((hinv.const_mul 24).add ((hinv.pow 2).const_mul 8)).add (hinv.pow 3)
    have hden : Filter.Tendsto (fun x : ℝ => 8 + 4 * x⁻¹ + x⁻¹ ^ 2 + θ * x⁻¹ ^ 3) Filter.atTop (nhds 8) := by
      simpa using (((tendsto_const_nhds (x := (8 : ℝ))).add (hinv.const_mul 4)).add (hinv.pow 2)).add
        ((hinv.pow 3).const_mul θ)
    have hq : Filter.Tendsto (fun x : ℝ => (24 * x⁻¹ + 8 * x⁻¹ ^ 2 + x⁻¹ ^ 3) / (8 + 4 * x⁻¹ + x⁻¹ ^ 2 + θ * x⁻¹ ^ 3))
        Filter.atTop (nhds 0) := by
      have hd := hnum.div hden (by norm_num : (8 : ℝ) ≠ 0)
      rw [zero_div] at hd
      exact hd
    refine hq.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [P', P]
    field_simp [hx.ne']
  have hP_rat1 : Filter.Tendsto (fun x : ℝ => P' (x + 1) / P θ (x + 1)) Filter.atTop (nhds 0) :=
    hP_rat.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
  have hall := (h1.add h2).sub ((hP_rat1.sub hP_rat).const_mul (1 / 6 : ℝ))
  simp only [add_zero, sub_self, mul_zero] at hall
  exact hall

private lemma h_tendsto_zero {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (h θ) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have h1 : Filter.Tendsto (fun x : ℝ => 1 - x * Real.log (1 + 1 / x)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hle : Real.log (1 + 1 / x) ≤ 1 / x := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / x)
        linarith
      have hm := mul_le_mul_of_nonneg_left hle hx.le
      rw [mul_one_div_cancel hx.ne'] at hm
      linarith
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : 0 < x + 1 := by linarith
      have hge : 1 - (1 + 1 / x)⁻¹ ≤ Real.log (1 + 1 / x) := Real.one_sub_inv_le_log_of_pos (by positivity)
      have hm := mul_le_mul_of_nonneg_left hge hx.le
      have hsimp : x * (1 - (1 + 1 / x)⁻¹) = x / (x + 1) := by
        field_simp [hx.ne', hx1.ne']; ring
      rw [hsimp] at hm
      have hbd : 1 - x / (x + 1) ≤ x⁻¹ := by
        rw [show 1 - x / (x + 1) = (x + 1)⁻¹ by field_simp [hx1.ne']; ring]
        exact inv_anti₀ hx (by linarith)
      linarith
  have h2 : Filter.Tendsto (fun x : ℝ => (1 / 6 : ℝ) * (Real.log (P θ (x + 1)) - Real.log (P θ x))) Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun x : ℝ => P θ (x + 1) / P θ x) Filter.atTop (nhds 1) := by
      have hnum : Filter.Tendsto (fun x : ℝ => 8 * (1 + x⁻¹) ^ 3 + 4 * (1 + x⁻¹) ^ 2 * x⁻¹ + (1 + x⁻¹) * x⁻¹ ^ 2 + θ * x⁻¹ ^ 3)
          Filter.atTop (nhds 8) := by
        have h1x : Filter.Tendsto (fun x : ℝ => 1 + x⁻¹) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        simpa using ((((h1x.pow 3).const_mul 8).add (((h1x.pow 2).const_mul 4).mul hinv)).add (h1x.mul (hinv.pow 2))).add
          ((hinv.pow 3).const_mul θ)
      have hden : Filter.Tendsto (fun x : ℝ => 8 + 4 * x⁻¹ + x⁻¹ ^ 2 + θ * x⁻¹ ^ 3) Filter.atTop (nhds 8) := by
        simpa using (((tendsto_const_nhds (x := (8 : ℝ))).add (hinv.const_mul 4)).add (hinv.pow 2)).add
          ((hinv.pow 3).const_mul θ)
      have hdiv : Filter.Tendsto (fun x : ℝ =>
          (8 * (1 + x⁻¹) ^ 3 + 4 * (1 + x⁻¹) ^ 2 * x⁻¹ + (1 + x⁻¹) * x⁻¹ ^ 2 + θ * x⁻¹ ^ 3) /
          (8 + 4 * x⁻¹ + x⁻¹ ^ 2 + θ * x⁻¹ ^ 3)) Filter.atTop (nhds 1) := by
        have hd := hnum.div hden (by norm_num : (8 : ℝ) ≠ 0)
        rw [div_self (by norm_num : (8 : ℝ) ≠ 0)] at hd
        exact hd
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp [P]
      field_simp [hx.ne']
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).const_mul (1 / 6 : ℝ)
    simp only [Real.log_one, mul_zero] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [Real.log_div (P_pos hθ (by linarith)).ne' (P_pos hθ hx).ne']
  have hall := h1.sub h2
  simp only [sub_self] at hall
  exact hall

private lemma g_tendsto_zero {θ : ℝ} (hθ : 0 < θ) (x : ℝ) (hx : 1 ≤ x) :
    Filter.Tendsto (fun n : ℕ => g θ (x + n)) Filter.atTop (nhds 0) := by
  let m₀ : ℕ := Nat.floor x
  let α : ℝ := x - m₀
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hα1 : α < 1 := by
    have := Nat.lt_floor_add_one x
    dsimp [α, m₀]; linarith
  have hx_eq : ∀ n : ℕ, x + (n : ℝ) = ((n + m₀ : ℕ) : ℝ) + α := fun n => by
    dsimp [α]; push_cast; ring
  have h_stirling : Filter.Tendsto (fun k : ℕ =>
      Real.log (Real.Gamma ((k : ℝ) + 1)) - Real.log (Real.sqrt Real.pi) -
        (k : ℝ) * Real.log (k : ℝ) + (k : ℝ) - (1 / 2 : ℝ) * Real.log (2 * (k : ℝ)))
      Filter.atTop (nhds 0) := by
    have hlog := (Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi
    have hsub : Filter.Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k) - Real.log (Real.sqrt Real.pi))
        Filter.atTop (nhds 0) := by
      simpa using hlog.sub (tendsto_const_nhds (x := Real.log (Real.sqrt Real.pi)))
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have he_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
    have hG : Real.Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) := Real.Gamma_nat_eq_factorial k
    dsimp [Stirling.stirlingSeq]
    rw [hG, Real.log_div hfac_pos.ne' (mul_ne_zero (Real.sqrt_ne_zero'.mpr h2k_pos) he_pos.ne'),
      Real.log_mul (Real.sqrt_ne_zero'.mpr h2k_pos) he_pos.ne', Real.log_sqrt h2k_pos.le,
      Real.log_pow, Real.log_div hk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have h_st_shift := h_stirling.comp (Filter.tendsto_add_atTop_nat m₀)
  have h_inv : Filter.Tendsto (fun n : ℕ => (((n + m₀ : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat m₀)
  have h_err1 : Filter.Tendsto (fun n : ℕ =>
      α - ((n + m₀ : ℕ) : ℝ) * Real.log (1 + α / ((n + m₀ : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h_inv.const_mul (α ^ 2) : Filter.Tendsto (fun n : ℕ => α ^ 2 * (((n + m₀ : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hm : (0 : ℝ) < ((n + m₀ : ℕ) : ℝ) := by positivity
      have h1 : Real.log (1 + α / ((n + m₀ : ℕ) : ℝ)) ≤ α / ((n + m₀ : ℕ) : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + α / ((n + m₀ : ℕ) : ℝ))
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hm.le
      rw [mul_div_cancel₀ _ hm.ne'] at h2
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hm : (0 : ℝ) < ((n + m₀ : ℕ) : ℝ) := by positivity
      have hma : (0 : ℝ) < ((n + m₀ : ℕ) : ℝ) + α := by linarith
      have h1 : 1 - (1 + α / ((n + m₀ : ℕ) : ℝ))⁻¹ ≤ Real.log (1 + α / ((n + m₀ : ℕ) : ℝ)) :=
        Real.one_sub_inv_le_log_of_pos (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hm.le
      have hsimp : ((n + m₀ : ℕ) : ℝ) * (1 - (1 + α / ((n + m₀ : ℕ) : ℝ))⁻¹) =
          α * ((n + m₀ : ℕ) : ℝ) / (((n + m₀ : ℕ) : ℝ) + α) := by
        field_simp [hm.ne', hma.ne']; ring
      rw [hsimp] at h2
      have hle : α - α * ((n + m₀ : ℕ) : ℝ) / (((n + m₀ : ℕ) : ℝ) + α) ≤ α ^ 2 * (((n + m₀ : ℕ) : ℝ))⁻¹ := by
        have hdiff : α - α * ((n + m₀ : ℕ) : ℝ) / (((n + m₀ : ℕ) : ℝ) + α) = α ^ 2 / (((n + m₀ : ℕ) : ℝ) + α) := by
          field_simp [hma.ne']; ring
        rw [hdiff, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hm (by linarith)) (sq_nonneg α)
      linarith
  have h_err2 : Filter.Tendsto (fun n : ℕ =>
      (1 / 6 : ℝ) * Real.log (8 * ((n + m₀ : ℕ) : ℝ) ^ 3 / P θ (((n + m₀ : ℕ) : ℝ) + α)))
      Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun n : ℕ =>
        8 / (8 * (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) ^ 3 +
             4 * (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) ^ 2 * (((n + m₀ : ℕ) : ℝ))⁻¹ +
             (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) * (((n + m₀ : ℕ) : ℝ))⁻¹ ^ 2 +
             θ * (((n + m₀ : ℕ) : ℝ))⁻¹ ^ 3)) Filter.atTop (nhds 1) := by
      have hden : Filter.Tendsto (fun n : ℕ =>
          8 * (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) ^ 3 +
          4 * (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) ^ 2 * (((n + m₀ : ℕ) : ℝ))⁻¹ +
          (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) * (((n + m₀ : ℕ) : ℝ))⁻¹ ^ 2 +
          θ * (((n + m₀ : ℕ) : ℝ))⁻¹ ^ 3) Filter.atTop (nhds 8) := by
        have h1 : Filter.Tendsto (fun n : ℕ => 1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h_inv.const_mul α)
        simpa using ((((h1.pow 3).const_mul 8).add (((h1.pow 2).const_mul 4).mul h_inv)).add
          (h1.mul (h_inv.pow 2))).add ((h_inv.pow 3).const_mul θ)
      have hd := (tendsto_const_nhds (x := (8 : ℝ))).div hden (by norm_num : (8 : ℝ) ≠ 0)
      rw [div_self (by norm_num : (8 : ℝ) ≠ 0)] at hd
      exact hd
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).const_mul (1 / 6 : ℝ)
    simp only [Real.log_one, mul_zero] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hm : ((n + m₀ : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    congr 2
    dsimp [P]
    field_simp [hm]
  have h_err3 : Filter.Tendsto (fun n : ℕ =>
      α * Real.log ((((n + m₀ : ℕ) : ℝ) + 1) / (((n + m₀ : ℕ) : ℝ) + α))) Filter.atTop (nhds 0) := by
    have hq : Filter.Tendsto (fun n : ℕ =>
        (1 + (((n + m₀ : ℕ) : ℝ))⁻¹) / (1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹)) Filter.atTop (nhds 1) := by
      have hnum : Filter.Tendsto (fun n : ℕ => 1 + (((n + m₀ : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h_inv
      have hden : Filter.Tendsto (fun n : ℕ => 1 + α * (((n + m₀ : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (h_inv.const_mul α)
      have hd := hnum.div hden one_ne_zero
      rw [div_one] at hd
      exact hd
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hq).const_mul α
    simp only [Real.log_one, mul_zero] at hlog
    refine hlog.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hm : ((n + m₀ : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    congr 2
    field_simp [hm]
  have hL := (h_st_shift.add h_err1).add h_err2
  have hU := hL.add h_err3
  simp only [add_zero] at hL hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    set m : ℝ := ((n + m₀ : ℕ) : ℝ)
    have hm : 0 < m := by positivity
    have hma : 0 < m + α := by linarith
    have hP : 0 < P θ (m + α) := P_pos hθ hma
    have hcv := Real.convexOn_log_Gamma.2 (show (m + α) ∈ Set.Ioi (0 : ℝ) from hma)
      (show (0 : ℝ) < m + α + 1 by linarith) hα0 (by linarith : 0 ≤ 1 - α) (by ring)
    have hcomb : α • (m + α) + (1 - α) • (m + α + 1) = m + 1 := by simp [smul_eq_mul]; ring
    rw [hcomb] at hcv
    simp only [Function.comp_apply, smul_eq_mul] at hcv
    have hG_rec : Real.Gamma (m + α + 1) = (m + α) * Real.Gamma (m + α) := Real.Gamma_add_one hma.ne'
    have hGp : 0 < Real.Gamma (m + α) := Real.Gamma_pos_of_pos hma
    have hlog_rec : Real.log (Real.Gamma (m + α)) = Real.log (Real.Gamma (m + α + 1)) - Real.log (m + α) := by
      have := Real.log_mul hma.ne' hGp.ne'
      rw [← hG_rec] at this
      linarith
    rw [hlog_rec] at hcv
    have hlb : Real.log (Real.Gamma (m + 1)) + α * Real.log (m + α) ≤ Real.log (Real.Gamma (m + α + 1)) := by
      linarith
    have hlog1 : Real.log (1 + α / m) = Real.log (m + α) - Real.log m := by
      rw [show 1 + α / m = (m + α) / m by field_simp [hm.ne'], Real.log_div hma.ne' hm.ne']
    have hlog8 : (1 / 6 : ℝ) * Real.log (8 * m ^ 3 / P θ (m + α)) =
        (1 / 2 : ℝ) * Real.log (2 * m) - (1 / 6 : ℝ) * Real.log (P θ (m + α)) := by
      rw [Real.log_div (by positivity) hP.ne', show 8 * m ^ 3 = (2 * m) ^ 3 by ring, Real.log_pow]
      push_cast; ring
    dsimp only [Function.comp_apply]
    rw [hx_eq n, g, hlog1, hlog8]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    set m : ℝ := ((n + m₀ : ℕ) : ℝ)
    have hm : 0 < m := by positivity
    have hma : 0 < m + α := by linarith
    have hm1 : 0 < m + 1 := by linarith
    have hP : 0 < P θ (m + α) := P_pos hθ hma
    have hcv := Real.convexOn_log_Gamma.2 (show (m + 1) ∈ Set.Ioi (0 : ℝ) from hm1)
      (show (0 : ℝ) < m + 1 + 1 by linarith) (by linarith : 0 ≤ 1 - α) hα0 (by ring)
    have hcomb : (1 - α) • (m + 1) + α • (m + 1 + 1) = m + α + 1 := by simp [smul_eq_mul]; ring
    rw [hcomb] at hcv
    simp only [Function.comp_apply, smul_eq_mul] at hcv
    have hG_rec : Real.Gamma (m + 1 + 1) = (m + 1) * Real.Gamma (m + 1) := Real.Gamma_add_one hm1.ne'
    have hGp : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos hm1
    have hlog_rec : Real.log (Real.Gamma (m + 1 + 1)) = Real.log (m + 1) + Real.log (Real.Gamma (m + 1)) := by
      rw [hG_rec, Real.log_mul hm1.ne' hGp.ne']
    rw [hlog_rec] at hcv
    have hub : Real.log (Real.Gamma (m + α + 1)) ≤ Real.log (Real.Gamma (m + 1)) + α * Real.log (m + 1) := by
      linarith
    have hlog1 : Real.log (1 + α / m) = Real.log (m + α) - Real.log m := by
      rw [show 1 + α / m = (m + α) / m by field_simp [hm.ne'], Real.log_div hma.ne' hm.ne']
    have hlog8 : (1 / 6 : ℝ) * Real.log (8 * m ^ 3 / P θ (m + α)) =
        (1 / 2 : ℝ) * Real.log (2 * m) - (1 / 6 : ℝ) * Real.log (P θ (m + α)) := by
      rw [Real.log_div (by positivity) hP.ne', show 8 * m ^ 3 = (2 * m) ^ 3 by ring, Real.log_pow]
      push_cast; ring
    have hlog_rat : Real.log ((m + 1) / (m + α)) = Real.log (m + 1) - Real.log (m + α) :=
      Real.log_div hm1.ne' hma.ne'
    dsimp only [Function.comp_apply]
    rw [hx_eq n, g, hlog1, hlog8, hlog_rat]
    linarith

private lemma strictMono_lt_of_tendsto_zero {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ≥ a, HasDerivAt f (f' x) x)
    (hpos : ∀ x ≥ a, 0 < f' x)
    (htend : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∀ x ≥ a, f x < 0 := by
  have hsm : StrictMonoOn f (Set.Ici a) :=
    strictMonoOn_of_deriv_pos (convex_Ici a)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x hx.le).deriv]
        exact hpos x hx.le)
  intro x hx
  have hlt : f x < f (x + 1) := hsm hx (by show a ≤ x + 1; linarith) (by linarith)
  have hle : f (x + 1) ≤ 0 := ge_of_tendsto htend (by
    filter_upwards [Filter.eventually_ge_atTop (x + 1)] with y hy
    rcases eq_or_lt_of_le hy with rfl | hxy
    · exact le_rfl
    · exact (hsm (by show a ≤ x + 1; linarith) (by show a ≤ y; linarith) hxy).le)
  linarith

private lemma strictAnti_gt_of_tendsto_zero {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ≥ a, HasDerivAt f (f' x) x)
    (hneg : ∀ x ≥ a, f' x < 0)
    (htend : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∀ x ≥ a, 0 < f x := by
  have h := strictMono_lt_of_tendsto_zero (f := fun x => -f x) (f' := fun x => -f' x) (a := a)
    (fun x hx => (hd x hx).neg) (fun x hx => neg_pos.mpr (hneg x hx)) (by simpa using htend.neg)
  intro x hx
  linarith [h x hx]

private noncomputable def num100 (x : ℝ) : ℝ := (-35840000000 : ℝ) * x ^ 9 + (-74240000000 : ℝ) * x ^ 8 + (94400000000 : ℝ) * x ^ 7 + (344727040000 : ℝ) * x ^ 6 + (218588160000 : ℝ) * x ^ 5 + (-108185600000 : ℝ) * x ^ 4 + (-166394712800 : ℝ) * x ^ 3 + (-58295165600 : ℝ) * x ^ 2 + (-6742842000 : ℝ) * x ^ 1 + (5077803 : ℝ) * x ^ 0
private noncomputable def dnum100 (x : ℝ) : ℝ := (-322560000000 : ℝ) * x ^ 8 + (-593920000000 : ℝ) * x ^ 7 + (660800000000 : ℝ) * x ^ 6 + (2068362240000 : ℝ) * x ^ 5 + (1092940800000 : ℝ) * x ^ 4 + (-432742400000 : ℝ) * x ^ 3 + (-499184138400 : ℝ) * x ^ 2 + (-116590331200 : ℝ) * x ^ 1 + (-6742842000 : ℝ) * x ^ 0

private lemma h''_100_eq {x : ℝ} (hx : 0 < x) :
    h'' (1 / 100) x = num100 x / (3 * x * (x + 1) ^ 2 * (100 * P (1 / 100) x) ^ 2 * (100 * P (1 / 100) (x + 1)) ^ 2) := by
  have hx1 : 0 < x + 1 := by linarith
  have hP0 : 0 < P (1 / 100) x := P_pos (by norm_num) hx
  have hP1 : 0 < P (1 / 100) (x + 1) := P_pos (by norm_num) hx1
  have hden : 0 < 3 * x * (x + 1) ^ 2 * (100 * P (1 / 100) x) ^ 2 * (100 * P (1 / 100) (x + 1)) ^ 2 := by positivity
  rw [eq_div_iff hden.ne']
  dsimp [h'', P, P', P'', num100]
  field_simp [hx.ne', hx1.ne', hP0.ne', hP1.ne']
  ring

private lemma num100_pos_on_1_2 {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : 0 < num100 x := by
  set s : ℝ := 2 - x
  set u : ℝ := x - 1
  have hs : 0 ≤ s := by linarith
  have hu : 0 ≤ u := by linarith
  have hx_eq : x = s + 2 * u := by dsimp [s, u]; ring
  have hid : num100 x = (208021957403 : ℝ) * s ^ 9 * u ^ 0 + (3722560945027 : ℝ) * s ^ 8 * u ^ 1 + (27055331389708 : ℝ) * s ^ 7 * u ^ 2 + (107246742976252 : ℝ) * s ^ 6 * u ^ 3 + (257318165762378 : ℝ) * s ^ 5 * u ^ 4 + (386053853688778 : ℝ) * s ^ 4 * u ^ 5 + (355937833556252 : ℝ) * s ^ 3 * u ^ 6 + (185600174705708 : ℝ) * s ^ 2 * u ^ 7 + (42616062759027 : ℝ) * s ^ 1 * u ^ 8 + (476243109003 : ℝ) * s ^ 0 * u ^ 9 := by
    have hs' : s = 1 - u := by dsimp [s, u]; ring
    rw [hx_eq]; dsimp [num100]; rw [hs']; ring
  rw [hid]
  have h_pos_term : 0 < s ^ 9 + u ^ 9 := by
    by_cases h : 0 < s
    · positivity
    · have hu1 : u = 1 := by linarith
      rw [hu1]; positivity
  nlinarith [pow_nonneg hs 9, pow_nonneg hu 9,
    mul_nonneg (pow_nonneg hs 8) hu, mul_nonneg (pow_nonneg hs 7) (pow_nonneg hu 2),
    mul_nonneg (pow_nonneg hs 6) (pow_nonneg hu 3), mul_nonneg (pow_nonneg hs 5) (pow_nonneg hu 4),
    mul_nonneg (pow_nonneg hs 4) (pow_nonneg hu 5), mul_nonneg (pow_nonneg hs 3) (pow_nonneg hu 6),
    mul_nonneg (pow_nonneg hs 2) (pow_nonneg hu 7), mul_nonneg hs (pow_nonneg hu 8)]

private lemma num100_neg_ge_3 {x : ℝ} (hx : 3 ≤ x) : num100 x < 0 := by
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by linarith
  have hx_eq : x = 3 + t := by dsimp [t]; ring
  have hid : -num100 x = (35840000000 : ℝ) * t ^ 9 + (1041920000000 : ℝ) * t ^ 8 + (13299520000000 : ℝ) * t ^ 7 + (97666472960000 : ℝ) * t ^ 6 + (453768645120000 : ℝ) * t ^ 5 + (1379373132800000 : ℝ) * t ^ 4 + (2732971245912800 : ℝ) * t ^ 3 + (3384954273180800 : ℝ) * t ^ 2 + (2358888986761200 : ℝ) * t ^ 1 + (695452195744197 : ℝ) * t ^ 0 := by
    rw [hx_eq]; dsimp [num100]; ring
  linarith [show 0 < -num100 x by rw [hid]; positivity]

private lemma dnum100_neg_on_2_3 {x : ℝ} (h2 : 2 ≤ x) (h3 : x ≤ 3) : dnum100 x < 0 := by
  set s : ℝ := 3 - x
  set u : ℝ := x - 2
  have hs : 0 ≤ s := by linarith
  have hu : 0 ≤ u := by linarith
  have hx_eq : x = 2 * s + 3 * u := by dsimp [s, u]; ring
  have hid : dnum100 x = (-38329874778000 : ℝ) * s ^ 8 * u ^ 0 + (-583006149108800 : ℝ) * s ^ 7 * u ^ 1 + (-3637752390116000 : ℝ) * s ^ 6 * u ^ 2 + (-12443707643379200 : ℝ) * s ^ 5 * u ^ 3 + (-25840516586304000 : ℝ) * s ^ 4 * u ^ 4 + (-33605693680264000 : ℝ) * s ^ 3 * u ^ 5 + (-26858445542520800 : ℝ) * s ^ 2 * u ^ 6 + (-12101203347728000 : ℝ) * s ^ 1 * u ^ 7 + (-2358888986761200 : ℝ) * s ^ 0 * u ^ 8 := by
    have hs' : s = 1 - u := by dsimp [s, u]; ring
    rw [hx_eq]; dsimp [dnum100]; rw [hs']; ring
  rw [hid]
  have h_pos_term : 0 < s ^ 8 + u ^ 8 := by
    by_cases h : 0 < s
    · positivity
    · have hu1 : u = 1 := by linarith
      rw [hu1]; positivity
  nlinarith [pow_nonneg hs 8, pow_nonneg hu 8,
    mul_nonneg (pow_nonneg hs 7) hu, mul_nonneg (pow_nonneg hs 6) (pow_nonneg hu 2),
    mul_nonneg (pow_nonneg hs 5) (pow_nonneg hu 3), mul_nonneg (pow_nonneg hs 4) (pow_nonneg hu 4),
    mul_nonneg (pow_nonneg hs 3) (pow_nonneg hu 5), mul_nonneg (pow_nonneg hs 2) (pow_nonneg hu 6),
    mul_nonneg hs (pow_nonneg hu 7)]

private lemma hasDerivAt_num100 (x : ℝ) : HasDerivAt num100 (dnum100 x) x := by
  have h := (((((((((((hasDerivAt_pow 9 x).const_mul (-35840000000 : ℝ)).add ((hasDerivAt_pow 8 x).const_mul (-74240000000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (94400000000 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (344727040000 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (218588160000 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (-108185600000 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-166394712800 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-58295165600 : ℝ))).add ((hasDerivAt_pow 1 x).const_mul (-6742842000 : ℝ))).add ((hasDerivAt_pow 0 x).const_mul (5077803 : ℝ)))
  exact h.congr_deriv (by dsimp [dnum100]; ring)

private lemma h_100_one_lt_zero : h (1 / 100) 1 < 0 := by
  dsimp [h, P]
  have h1 : Real.log (8 * (1 + 1) ^ 3 + 4 * (1 + 1) ^ 2 + (1 + 1) + 1 / 100) -
      Real.log (8 * 1 ^ 3 + 4 * 1 ^ 2 + 1 + 1 / 100) = Real.log (8201 / 1301 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [h1]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he6 : Real.exp 6 < 64 * (8201 / 1301 : ℝ) := by
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc Real.exp 1 ^ 6 < (2.7182818286 : ℝ) ^ 6 := by gcongr
      _ < 64 * (8201 / 1301 : ℝ) := by norm_num
  have hlog : (6 : ℝ) < Real.log (64 * (8201 / 1301 : ℝ)) := by
    rw [← Real.log_exp 6]
    exact Real.log_lt_log (Real.exp_pos 6) he6
  have hsplit : Real.log (64 * (8201 / 1301 : ℝ)) = 6 * Real.log (1 + 1 / (1 : ℝ)) + Real.log (8201 / 1301 : ℝ) := by
    rw [Real.log_mul (by norm_num) (by norm_num), show (64 : ℝ) = (1 + 1 / (1 : ℝ)) ^ 6 by norm_num, Real.log_pow]
    push_cast; ring
  linarith

private lemma h_100_neg {x : ℝ} (hx : 1 ≤ x) : h (1 / 100) x < 0 := by
  have hcont : ContinuousOn num100 (Set.Icc 2 3) :=
    fun t _ => (hasDerivAt_num100 t).continuousAt.continuousWithinAt
  have h2pos : 0 < num100 2 := num100_pos_on_1_2 (by norm_num) (by norm_num)
  have h3neg : num100 3 < 0 := num100_neg_ge_3 (by norm_num)
  have hmem : (0 : ℝ) ∈ Set.Icc (num100 3) (num100 2) := ⟨h3neg.le, h2pos.le⟩
  obtain ⟨x₀, ⟨hx₀2, hx₀3⟩, hx₀_zero⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hcont hmem
  have hanti_num : StrictAntiOn num100 (Set.Icc 2 3) :=
    strictAntiOn_of_deriv_neg (convex_Icc 2 3) hcont (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hasDerivAt_num100 t).deriv]
      exact dnum100_neg_on_2_3 ht.1.le ht.2.le)
  have h_nn : ∀ t ∈ Set.Icc 1 x₀, 0 ≤ h'' (1 / 100) t := by
    intro t ⟨ht1, htx₀⟩
    rw [h''_100_eq (by linarith)]
    have ht0 : 0 < t := by linarith
    have hP0 : 0 < P (1 / 100) t := P_pos (by norm_num) ht0
    have hP1 : 0 < P (1 / 100) (t + 1) := P_pos (by norm_num) (by linarith)
    refine div_nonneg ?_ (by positivity)
    by_cases ht2 : t ≤ 2
    · exact (num100_pos_on_1_2 ht1 ht2).le
    · push Not at ht2
      rcases eq_or_lt_of_le htx₀ with rfl | hlt
      · exact hx₀_zero.ge
      · exact (hx₀_zero ▸ hanti_num ⟨ht2.le, by linarith⟩ ⟨hx₀2, hx₀3⟩ hlt).le
  have h_np : ∀ t ≥ x₀, h'' (1 / 100) t ≤ 0 := by
    intro t ht
    rw [h''_100_eq (by linarith)]
    have ht0 : 0 < t := by linarith
    have hP0 : 0 < P (1 / 100) t := P_pos (by norm_num) ht0
    have hP1 : 0 < P (1 / 100) (t + 1) := P_pos (by norm_num) (by linarith)
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    by_cases ht3 : 3 ≤ t
    · exact (num100_neg_ge_3 ht3).le
    · push Not at ht3
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact hx₀_zero.le
      · exact (hx₀_zero ▸ hanti_num ⟨hx₀2, hx₀3⟩ ⟨by linarith, ht3.le⟩ hlt).le
  have h_strict_3 : ∀ t ≥ 3, h'' (1 / 100) t < 0 := by
    intro t ht
    rw [h''_100_eq (by linarith)]
    have ht0 : 0 < t := by linarith
    have hP0 : 0 < P (1 / 100) t := P_pos (by norm_num) ht0
    have hP1 : 0 < P (1 / 100) (t + 1) := P_pos (by norm_num) (by linarith)
    exact div_neg_of_neg_of_pos (num100_neg_ge_3 ht) (by positivity)
  have h'_pos_3 : ∀ t ≥ 3, 0 < h' (1 / 100) t :=
    strictAnti_gt_of_tendsto_zero (fun t ht => hasDerivAt_h' (by norm_num) (by linarith)) h_strict_3
      (h'_tendsto_zero (by norm_num))
  have h_neg_3 : ∀ t ≥ 3, h (1 / 100) t < 0 :=
    strictMono_lt_of_tendsto_zero (fun t ht => hasDerivAt_h (by norm_num) (by linarith)) h'_pos_3
      (h_tendsto_zero (by norm_num))
  have h'_anti : AntitoneOn (h' (1 / 100)) (Set.Ici x₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici x₀)
      (fun t ht => (hasDerivAt_h' (θ := 1 / 100) (by norm_num) (by have : x₀ ≤ t := ht; linarith)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have : x₀ < t := ht
        exact (hasDerivAt_h' (θ := 1 / 100) (by norm_num) (by linarith)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have : x₀ < t := ht
        rw [(hasDerivAt_h' (θ := 1 / 100) (by norm_num) (by linarith)).deriv]
        exact h_np t ht.le)
  have h'_nn_x0 : ∀ t ≥ x₀, 0 ≤ h' (1 / 100) t := fun t ht =>
    le_of_tendsto (h'_tendsto_zero (θ := 1 / 100) (by norm_num)) (by
      filter_upwards [Filter.eventually_ge_atTop t] with y hy
      exact h'_anti ht (by show x₀ ≤ y; linarith) hy)
  have h_mono_x0 : MonotoneOn (h (1 / 100)) (Set.Ici x₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x₀)
      (fun t ht => (hasDerivAt_h (θ := 1 / 100) (by norm_num) (by have : x₀ ≤ t := ht; linarith)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have : x₀ < t := ht
        exact (hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have : x₀ < t := ht
        rw [(hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith)).deriv]
        exact h'_nn_x0 t ht.le)
  have h_neg_x0 : ∀ t ≥ x₀, h (1 / 100) t < 0 := fun t ht => by
    by_cases ht3 : 3 ≤ t
    · exact h_neg_3 t ht3
    · push Not at ht3
      exact lt_of_le_of_lt (h_mono_x0 ht (by show x₀ ≤ 3; linarith) ht3.le) (h_neg_3 3 le_rfl)
  by_cases hxx₀ : x₀ ≤ x
  · exact h_neg_x0 x hxx₀
  · push Not at hxx₀
    have h'_mono : MonotoneOn (h' (1 / 100)) (Set.Icc 1 x₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 x₀)
        (fun t ht => (hasDerivAt_h' (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hasDerivAt_h' (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_h' (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).deriv]
          exact h_nn t ⟨ht.1.le, ht.2.le⟩)
    by_cases hdx : h' (1 / 100) x ≤ 0
    · have h_anti : AntitoneOn (h (1 / 100)) (Set.Icc 1 x) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 1 x)
          (fun t ht => (hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).deriv]
            exact (h'_mono ⟨ht.1.le, by linarith [ht.2]⟩ ⟨hx, hxx₀.le⟩ ht.2.le).trans hdx)
      exact lt_of_le_of_lt (h_anti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx) h_100_one_lt_zero
    · push Not at hdx
      have h_mono : MonotoneOn (h (1 / 100)) (Set.Icc x x₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
          (fun t ht => (hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).continuousAt.continuousWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hasDerivAt_h (θ := 1 / 100) (by norm_num) (by linarith [ht.1])).deriv]
            exact hdx.le.trans (h'_mono ⟨hx, hxx₀.le⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1.le))
      exact lt_of_le_of_lt (h_mono ⟨le_rfl, hxx₀.le⟩ ⟨hxx₀.le, le_rfl⟩ hxx₀.le) (h_neg_x0 x₀ le_rfl)

end RamanujanLowerHelpers

theorem solution (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt Real.pi * (x / Real.exp 1) ^ x *
        (8 * x ^ (3 : ℕ) + 4 * x ^ (2 : ℕ) + x + 1 / 100) ^ ((1 : ℝ) / 6) <
      Real.Gamma (x + 1) := by
  have h_dec : ∀ n : ℕ, g (1 / 100) (x + ((n + 1 : ℕ) : ℝ)) < g (1 / 100) (x + n) := fun n => by
    have hdiff := g_succ_sub_g (θ := 1 / 100) (x := x + n) (by positivity)
    have hneg := h_100_neg (x := x + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    push_cast
    rw [← add_assoc]
    linarith
  have h_anti : StrictAnti (fun n : ℕ => g (1 / 100) (x + n)) := strictAnti_nat_of_succ_lt h_dec
  have hg_gt : 0 < g (1 / 100) x := by
    have h10 : g (1 / 100) (x + ((1 : ℕ) : ℝ)) < g (1 / 100) x := by simpa using h_dec 0
    have h01 : 0 ≤ g (1 / 100) (x + ((1 : ℕ) : ℝ)) := le_of_tendsto (g_tendsto_zero (θ := 1 / 100) (by norm_num) x hx) (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact h_anti.antitone hn)
    linarith
  have hG_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hP_pos : 0 < P (1 / 100) x := P_pos (by norm_num) (by linarith)
  have hlog_lhs : Real.log (Real.sqrt Real.pi * (x / Real.exp 1) ^ x * P (1 / 100) x ^ ((1 : ℝ) / 6)) =
      Real.log (Real.sqrt Real.pi) + x * Real.log x - x + (1 / 6 : ℝ) * Real.log (P (1 / 100) x) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow hP_pos, Real.log_div (by linarith) (Real.exp_pos 1).ne',
      Real.log_exp]
    ring
  have hlog_lt : Real.log (Real.sqrt Real.pi * (x / Real.exp 1) ^ x * P (1 / 100) x ^ ((1 : ℝ) / 6)) <
      Real.log (Real.Gamma (x + 1)) := by
    rw [hlog_lhs]
    dsimp [g] at hg_gt
    linarith
  exact (Real.log_lt_log_iff (by positivity) hG_pos).mp hlog_lt
