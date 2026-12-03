-- Prove2me | solution 1 for LoeffenRenaud2010.lemma23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T01:39:02.866554+00:00
-- url     : https://prove2.me/submissions/6c012b7d-8974-45c3-8d59-5e6a2254b77b

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace LoeffenRenaud2010

private lemma pos_comb {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with h | h
  · have hb1 : b = 1 := by linarith
    rw [← h, hb1]; linarith
  · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]

private lemma logConvex_nonneg {φ : ℝ → ℝ} (h : LogConvex φ) {x : ℝ} (hx : 0 < x) :
    0 ≤ φ x := by
  rcases h with h0 | ⟨hpos, _⟩
  · rw [h0 x hx]
  · exact le_of_lt (hpos x hx)

private lemma logConvex_rpow_ineq {φ : ℝ → ℝ} (h : LogConvex φ) {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ (a * x + b * y) ≤ (φ x) ^ a * (φ y) ^ b := by
  have hxy : 0 < a * x + b * y := pos_comb hx hy ha hb hab
  rcases h with h0 | ⟨hpos, hconv⟩
  · rw [h0 _ hxy, h0 _ hx, h0 _ hy]
    positivity
  · have hpx : 0 < φ x := hpos x hx
    have hpy : 0 < φ y := hpos y hy
    have hpxy : 0 < φ (a * x + b * y) := hpos _ hxy
    have hlog := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hlog
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpxy, Real.exp_add] at hexp
    rw [Real.rpow_def_of_pos hpx, Real.rpow_def_of_pos hpy, mul_comm (Real.log (φ x)),
      mul_comm (Real.log (φ y))]
    exact hexp

private lemma logConvex_const_mul {φ : ℝ → ℝ} (h : LogConvex φ) {c : ℝ} (hc : 0 < c) :
    LogConvex (fun x => c * φ x) := by
  rcases h with h0 | ⟨hpos, hconv⟩
  · left; intro x hx; show c * φ x = 0; rw [h0 x hx, mul_zero]
  · right
    refine ⟨fun x hx => mul_pos hc (hpos x hx), convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy : 0 < a * x + b * y := pos_comb hx hy ha hb hab
    have hlog := hconv.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hlog ⊢
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (hpos _ hxy)),
      Real.log_mul (ne_of_gt hc) (ne_of_gt (hpos x hx)),
      Real.log_mul (ne_of_gt hc) (ne_of_gt (hpos y hy))]
    have hcc : a * Real.log c + b * Real.log c = Real.log c := by
      rw [← add_mul, hab, one_mul]
    nlinarith [hcc, hlog]

private lemma logConvex_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {φ : ι → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hLC : ∀ᶠ i in l, LogConvex (φ i))
    (htend : ∀ x > (0 : ℝ), Tendsto (fun i => φ i x) l (𝓝 (ψ x))) :
    LogConvex ψ := by
  have hnn : ∀ x > (0 : ℝ), 0 ≤ ψ x := fun x hx =>
    ge_of_tendsto (htend x hx) (hLC.mono fun i hi => logConvex_nonneg hi hx)
  by_cases hall0 : ∀ x > (0 : ℝ), ψ x = 0
  · exact Or.inl hall0
  push Not at hall0
  rcases hall0 with ⟨x₀, hx₀, hne0⟩
  have hψx₀_pos : 0 < ψ x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hne0)
  have hpos : ∀ x > (0 : ℝ), 0 < ψ x := by
    intro y hy
    by_contra hnot
    have hψy0 : ψ y = 0 := le_antisymm (not_lt.mp hnot) (hnn y hy)
    have hy_ne : y ≠ x₀ := by rintro rfl; linarith
    -- Find z > 0 and t ∈ (0, 1) with x₀ = (1 - t) * y + t * z
    have hbetween : ∃ z > (0 : ℝ), ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x₀ = (1 - t) * y + t * z := by
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · refine ⟨2 * x₀, by linarith, (x₀ - y) / (2 * x₀ - y),
          div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
        have hd : (2 * x₀ - y) ≠ 0 := ne_of_gt (by linarith)
        have hs : (x₀ - y) / (2 * x₀ - y) * (2 * x₀ - y) = x₀ - y := by
          first | exact div_mul_cancel₀ _ hd | field_simp
        nlinarith [hs]
      · refine ⟨x₀ / 2, by linarith, (y - x₀) / (y - x₀ / 2),
          div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
        have hd : (y - x₀ / 2) ≠ 0 := ne_of_gt (by linarith)
        have hs : (y - x₀) / (y - x₀ / 2) * (y - x₀ / 2) = y - x₀ := by
          first | exact div_mul_cancel₀ _ hd | field_simp
        nlinarith [hs]
    rcases hbetween with ⟨z, hz, t, ht0, ht1, hx₀_eq⟩
    have h1mt : 0 < 1 - t := by linarith
    have hev_le : ∀ᶠ i in l, φ i x₀ ≤ (φ i y) ^ (1 - t) * (φ i z) ^ t := by
      filter_upwards [hLC] with i hi
      rw [hx₀_eq]
      exact logConvex_rpow_ineq hi hy hz (le_of_lt h1mt) (le_of_lt ht0) (by ring)
    have htend_rhs : Tendsto (fun i => (φ i y) ^ (1 - t) * (φ i z) ^ t) l
        (𝓝 ((ψ y) ^ (1 - t) * (ψ z) ^ t)) :=
      ((htend y hy).rpow_const (Or.inr (le_of_lt h1mt))).mul ((htend z hz).rpow_const (Or.inr (le_of_lt ht0)))
    have hle : ψ x₀ ≤ (ψ y) ^ (1 - t) * (ψ z) ^ t :=
      le_of_tendsto_of_tendsto (htend x₀ hx₀) htend_rhs hev_le
    rw [hψy0, Real.zero_rpow (ne_of_gt h1mt), zero_mul] at hle
    linarith
  right
  refine ⟨hpos, convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : 0 < a * x + b * y := pos_comb hx hy ha hb hab
  have hev_pos : ∀ᶠ i in l, 0 < φ i x ∧ 0 < φ i y ∧ 0 < φ i (a * x + b * y) :=
    ((htend x hx).eventually (Ioi_mem_nhds (hpos x hx))).and
      (((htend y hy).eventually (Ioi_mem_nhds (hpos y hy))).and
        ((htend _ hxy).eventually (Ioi_mem_nhds (hpos _ hxy))))
  have hev_log : ∀ᶠ i in l,
      Real.log (φ i (a * x + b * y)) ≤ a * Real.log (φ i x) + b * Real.log (φ i y) := by
    filter_upwards [hLC, hev_pos] with i hi ⟨hix, hiy, hixy⟩
    rcases hi with h0 | ⟨_, hconv⟩
    · exfalso; linarith [h0 x hx]
    · simpa [smul_eq_mul] using hconv.2 hx hy ha hb hab
  have htend_L : Tendsto (fun i => Real.log (φ i (a * x + b * y))) l
      (𝓝 (Real.log (ψ (a * x + b * y)))) :=
    (Real.continuousAt_log (ne_of_gt (hpos _ hxy))).tendsto.comp (htend _ hxy)
  have htend_R : Tendsto (fun i => a * Real.log (φ i x) + b * Real.log (φ i y)) l
      (𝓝 (a * Real.log (ψ x) + b * Real.log (ψ y))) :=
    (((Real.continuousAt_log (ne_of_gt (hpos x hx))).tendsto.comp (htend x hx)).const_mul a).add
      (((Real.continuousAt_log (ne_of_gt (hpos y hy))).tendsto.comp (htend y hy)).const_mul b)
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto htend_L htend_R hev_log

private lemma logConvex_increments_of_logConvex_deriv {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hLC : LogConvex (deriv f))
    {h : ℝ} (hh : 0 < h) :
    LogConvex (fun x => f (x + h) - f x) := by
  have hhas : ∀ u > (0 : ℝ), HasDerivAt f (deriv f u) u := fun u hu =>
    (hf.differentiableAt (Ioi_mem_nhds hu)).hasDerivAt
  rcases hLC with h0 | ⟨hpos, hconv⟩
  · left
    intro x hx
    have hconst : f (x + h) = f x := by
      have hderiv_zero : ∀ u ∈ Icc x (x + h), deriv f u = 0 := fun u hu =>
        h0 u (lt_of_lt_of_le hx hu.1)
      have hdiff_on : DifferentiableOn ℝ f (Icc x (x + h)) :=
        hf.mono fun u hu => lt_of_lt_of_le hx hu.1
      have hhas_on : ∀ u ∈ uIcc x (x + h), HasDerivAt f 0 u := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
        simpa [h0 u hu0] using hhas u hu0
      have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x (x + h) :=
        intervalIntegrable_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas_on hint
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    linarith
  · have hcont_deriv : ContinuousOn (deriv f) (Ioi 0) := by
      have hlog_cont : ContinuousOn (fun u => Real.log (deriv f u)) (Ioi 0) :=
        hconv.continuousOn isOpen_Ioi
      have hexp_cont : ContinuousOn (fun u => Real.exp (Real.log (deriv f u))) (Ioi 0) :=
        Real.continuous_exp.comp_continuousOn hlog_cont
      exact hexp_cont.congr fun u hu => (Real.exp_log (hpos u hu)).symm
    have hftc_shift : ∀ x > (0 : ℝ), f (x + h) - f x = ∫ t in (0 : ℝ)..h, deriv f (x + t) := by
      intro x hx
      have hhas_on : ∀ u ∈ uIcc x (x + h), HasDerivAt f (deriv f u) u := by
        intro u hu
        rw [uIcc_of_le (by linarith)] at hu
        exact hhas u (lt_of_lt_of_le hx hu.1)
      have hint : IntervalIntegrable (deriv f) volume x (x + h) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith)]
        exact hcont_deriv.mono fun u hu => lt_of_lt_of_le hx hu.1
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hhas_on hint]
      have hcomp := intervalIntegral.integral_comp_add_left (f := deriv f) (a := 0) (b := h) x
      simpa using hcomp.symm
    have hcont_shift : ∀ x > (0 : ℝ), ContinuousOn (fun t : ℝ => deriv f (x + t)) (Icc 0 h) := by
      intro x hx
      refine hcont_deriv.comp (continuous_const.add continuous_id).continuousOn ?_
      intro t ht; exact lt_of_lt_of_le hx (by linarith [ht.1])
    have hinc_pos : ∀ x > (0 : ℝ), 0 < f (x + h) - f x := by
      intro x hx
      rw [hftc_shift x hx]
      exact intervalIntegral.integral_pos hh (hcont_shift x hx)
        (fun t ht => le_of_lt (hpos (x + t) (by linarith [ht.1])))
        ⟨0, ⟨le_rfl, le_of_lt hh⟩, hpos (x + 0) (by linarith)⟩
    right
    refine ⟨hinc_pos, convex_Ioi 0, ?_⟩
    intro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hxy : 0 < a * x + b * y := pos_comb hx hy ha hb hab
    set Ix : ℝ := f (x + h) - f x
    set Iy : ℝ := f (y + h) - f y
    set Ixy : ℝ := f ((a * x + b * y) + h) - f (a * x + b * y)
    have hIx : 0 < Ix := hinc_pos x hx
    have hIy : 0 < Iy := hinc_pos y hy
    have hIxy : 0 < Ixy := hinc_pos _ hxy
    have hden_pos : 0 < Ix ^ a * Iy ^ b := mul_pos (Real.rpow_pos_of_pos hIx a) (Real.rpow_pos_of_pos hIy b)
    -- Pointwise weighted AM-GM bound on [0, h]
    have hpt : ∀ t ∈ Icc (0 : ℝ) h,
        deriv f ((a * x + b * y) + t) / (Ix ^ a * Iy ^ b) ≤
        a * (deriv f (x + t) / Ix) + b * (deriv f (y + t) / Iy) := by
      intro t ht
      have hxt : 0 < x + t := by
        have : (0 : ℝ) < x := hx
        linarith [ht.1]
      have hyt : 0 < y + t := by
        have : (0 : ℝ) < y := hy
        linarith [ht.1]
      have hlin : (a * x + b * y) + t = a * (x + t) + b * (y + t) := by
        calc (a * x + b * y) + t = (a * x + b * y) + (a + b) * t := by rw [hab, one_mul]
          _ = a * (x + t) + b * (y + t) := by ring
      have hlc_pt : deriv f ((a * x + b * y) + t) ≤ (deriv f (x + t)) ^ a * (deriv f (y + t)) ^ b := by
        rw [hlin]
        exact logConvex_rpow_ineq (Or.inr ⟨hpos, hconv⟩) hxt hyt ha hb hab
      have hdiv_le : deriv f ((a * x + b * y) + t) / (Ix ^ a * Iy ^ b) ≤
          (deriv f (x + t) / Ix) ^ a * (deriv f (y + t) / Iy) ^ b := by
        rw [Real.div_rpow (le_of_lt (hpos _ hxt)) (le_of_lt hIx),
          Real.div_rpow (le_of_lt (hpos _ hyt)) (le_of_lt hIy), div_mul_div_comm]
        exact div_le_div_of_nonneg_right hlc_pt (le_of_lt hden_pos)
      have hamgm := Real.geom_mean_le_arith_mean2_weighted ha hb
        (le_of_lt (div_pos (hpos _ hxt) hIx)) (le_of_lt (div_pos (hpos _ hyt) hIy)) hab
      exact hdiv_le.trans hamgm
    -- Integrate both sides over [0, h]
    have hint_L : IntervalIntegrable (fun t => deriv f ((a * x + b * y) + t) / (Ix ^ a * Iy ^ b)) volume 0 h :=
      ((hcont_shift _ hxy).intervalIntegrable_of_Icc (le_of_lt hh)).div_const _
    have hint_Rx : IntervalIntegrable (fun t => a * (deriv f (x + t) / Ix)) volume 0 h :=
      (((hcont_shift x hx).intervalIntegrable_of_Icc (le_of_lt hh)).div_const _).const_mul _
    have hint_Ry : IntervalIntegrable (fun t => b * (deriv f (y + t) / Iy)) volume 0 h :=
      (((hcont_shift y hy).intervalIntegrable_of_Icc (le_of_lt hh)).div_const _).const_mul _
    have hint_le := intervalIntegral.integral_mono_on (le_of_lt hh) hint_L (hint_Rx.add hint_Ry) hpt
    rw [intervalIntegral.integral_div, ← hftc_shift _ hxy,
      intervalIntegral.integral_add hint_Rx hint_Ry,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      ← hftc_shift x hx, ← hftc_shift y hy] at hint_le
    change Ixy / (Ix ^ a * Iy ^ b) ≤ a * (Ix / Ix) + b * (Iy / Iy) at hint_le
    rw [div_self (ne_of_gt hIx), div_self (ne_of_gt hIy), mul_one, mul_one, hab] at hint_le
    have hIxy_le : Ixy ≤ Ix ^ a * Iy ^ b := (div_le_one hden_pos).mp hint_le
    have hlog_le := Real.log_le_log hIxy hIxy_le
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hIx a)) (ne_of_gt (Real.rpow_pos_of_pos hIy b)),
      Real.log_rpow hIx, Real.log_rpow hIy] at hlog_le
    simpa [smul_eq_mul, Ix, Iy, Ixy] using hlog_le

private lemma logConvex_deriv_of_logConvex_increments {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0))
    (hinc : ∀ h > (0 : ℝ), LogConvex (fun x => f (x + h) - f x)) :
    LogConvex (deriv f) := by
  refine logConvex_of_tendsto (l := 𝓝[>] (0 : ℝ))
    (φ := fun h x => h⁻¹ * (f (x + h) - f x)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact logConvex_const_mul (hinc h hh) (inv_pos.mpr hh)
  · intro x hx
    have hhas : HasDerivAt f (deriv f x) x := (hf.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhas
    have hmono := hslope.mono_left (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun h hh => ne_of_gt hh))
    simpa [smul_eq_mul] using hmono

end LoeffenRenaud2010

theorem solution :
    (∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioi 0) →
      (LoeffenRenaud2010.LogConvex (deriv f) ↔
        ∀ h > (0 : ℝ), LoeffenRenaud2010.LogConvex (fun x => f (x+h)-f x))) ∧
    (∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
      DifferentiableOn ℝ f (Ioi 0) →
      (∀ n, DifferentiableOn ℝ (g n) (Ioi 0)) →
      (∀ x > (0 : ℝ), Tendsto (fun n => g n x) atTop (𝓝 (f x))) →
      (∀ n, LoeffenRenaud2010.LogConvex (deriv (g n))) →
      LoeffenRenaud2010.LogConvex (deriv f)) := by
  have hpart1 : ∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioi 0) →
      (LoeffenRenaud2010.LogConvex (deriv f) ↔
        ∀ h > (0 : ℝ), LoeffenRenaud2010.LogConvex (fun x => f (x + h) - f x)) :=
    fun f hf =>
      ⟨fun hLC _ hh => LoeffenRenaud2010.logConvex_increments_of_logConvex_deriv hf hLC hh,
       fun hinc => LoeffenRenaud2010.logConvex_deriv_of_logConvex_increments hf hinc⟩
  refine ⟨hpart1, ?_⟩
  intro f g hf hg htend hgLC
  rw [hpart1 f hf]
  intro h hh
  refine LoeffenRenaud2010.logConvex_of_tendsto (l := atTop)
    (φ := fun n x => g n (x + h) - g n x) ?_ ?_
  · exact Eventually.of_forall fun n => (hpart1 (g n) (hg n)).mp (hgLC n) h hh
  · intro x hx
    exact (htend (x + h) (by linarith)).sub (htend x hx)
