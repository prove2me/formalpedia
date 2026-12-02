-- Prove2me | solution 1 for LefebvreVariations.ramanujan_gamma_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:04:12.799053+00:00
-- url     : https://prove2.me/submissions/4a484f3a-cece-477b-8eba-2ecc330a5ef7

import Mathlib

set_option autoImplicit false

section RamanujanUpperHelpers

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

private lemma h''_30_pos {x : ℝ} (hx : 1 ≤ x) : 0 < h'' (1 / 30) x := by
  set t : ℝ := x - 1
  have ht : 0 ≤ t := by linarith
  have hx_eq : x = 1 + t := by dsimp [t]; ring
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hP0 : 0 < P (1 / 30) x := P_pos (by norm_num) hx0
  have hP1 : 0 < P (1 / 30) (x + 1) := P_pos (by norm_num) hx1
  have hden : 0 < x * (x + 1) ^ 2 * (30 * P (1 / 30) x) ^ 2 * (30 * P (1 / 30) (x + 1)) ^ 2 := by positivity
  have hid : h'' (1 / 30) x = (380160000 * t ^ 8 + 4838400000 * t ^ 7 + 26528947200 * t ^ 6 + 81752832000 * t ^ 5 + 154702908000 * t ^ 4 + 183905733120 * t ^ 3 + 134016119400 * t ^ 2 + 54701858640 * t ^ 1 + 9570842041 * t ^ 0) / (x * (x + 1) ^ 2 * (30 * P (1 / 30) x) ^ 2 * (30 * P (1 / 30) (x + 1)) ^ 2) := by
    have hP0' : 30 * P (1 / 30) x ≠ 0 := by positivity
    have hP1' : 30 * P (1 / 30) (x + 1) ≠ 0 := by positivity
    rw [eq_div_iff hden.ne']
    dsimp [h'', P, P', P''] at *
    rw [hx_eq]
    field_simp [hx0.ne', hx1.ne', hP0.ne', hP1.ne', hP0', hP1']
    ring
  rw [hid]
  exact div_pos (by positivity) hden

end RamanujanUpperHelpers

theorem solution (x : ℝ) (hx : 1 ≤ x) :
    Real.Gamma (x + 1) <
      Real.sqrt Real.pi * (x / Real.exp 1) ^ x *
        (8 * x ^ (3 : ℕ) + 4 * x ^ (2 : ℕ) + x + 1 / 30) ^ ((1 : ℝ) / 6) := by
  have h'_neg : ∀ t ≥ 1, h' (1 / 30) t < 0 :=
    strictMono_lt_of_tendsto_zero (fun t ht => hasDerivAt_h' (by norm_num) (by linarith))
      (fun t ht => h''_30_pos ht) (h'_tendsto_zero (by norm_num))
  have h_pos : ∀ t ≥ 1, 0 < h (1 / 30) t :=
    strictAnti_gt_of_tendsto_zero (fun t ht => hasDerivAt_h (by norm_num) (by linarith))
      h'_neg (h_tendsto_zero (by norm_num))
  have h_inc : ∀ n : ℕ, g (1 / 30) (x + n) < g (1 / 30) (x + ((n + 1 : ℕ) : ℝ)) := fun n => by
    have hdiff := g_succ_sub_g (θ := 1 / 30) (x := x + n) (by positivity)
    have hpos := h_pos (x + n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    push_cast
    rw [← add_assoc]
    linarith
  have h_mono : StrictMono (fun n : ℕ => g (1 / 30) (x + n)) := strictMono_nat_of_lt_succ h_inc
  have hg_lt : g (1 / 30) x < 0 := by
    have h01 : g (1 / 30) x < g (1 / 30) (x + ((1 : ℕ) : ℝ)) := by simpa using h_inc 0
    have h10 : g (1 / 30) (x + ((1 : ℕ) : ℝ)) ≤ 0 := ge_of_tendsto (g_tendsto_zero (θ := 1 / 30) (by norm_num) x hx) (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact h_mono.monotone hn)
    linarith
  have hG_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hP_pos : 0 < P (1 / 30) x := P_pos (by norm_num) (by linarith)
  have hlog_rhs : Real.log (Real.sqrt Real.pi * (x / Real.exp 1) ^ x * P (1 / 30) x ^ ((1 : ℝ) / 6)) =
      Real.log (Real.sqrt Real.pi) + x * Real.log x - x + (1 / 6 : ℝ) * Real.log (P (1 / 30) x) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow hP_pos, Real.log_div (by linarith) (Real.exp_pos 1).ne',
      Real.log_exp]
    ring
  have hlog_lt : Real.log (Real.Gamma (x + 1)) <
      Real.log (Real.sqrt Real.pi * (x / Real.exp 1) ^ x * P (1 / 30) x ^ ((1 : ℝ) / 6)) := by
    rw [hlog_rhs]
    dsimp [g] at hg_lt
    linarith
  exact (Real.log_lt_log_iff hG_pos (by positivity)).mp hlog_lt
