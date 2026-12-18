-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_9_7_2
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:37:44.018733+00:00
-- url     : https://prove2.me/submissions/aa0a3c6c-ded5-4f73-8945-7ea7c77d977a

import Mathlib

open Filter Finset Topology Real

noncomputable section

private def A (n : ℕ) := ∑ i ∈ Ioc 0 n, 1 / √(i : ℝ)
private def B (n : ℕ) := ∑ i ∈ Ioc 0 n, Real.log (i : ℝ) / √(i : ℝ)
private def Z := (riemannZeta (1 / 2)).re

private lemma sum_pos_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, f i = ∑ i ∈ range n, f (i + 1) := by
  rw [show Ioc 0 n = Ico 1 (n + 1) by ext; simp; omega, sum_Ico_eq_sum_range]
  simp [add_comm]

-- Remove the pole before passing to a locally uniform limit.
private def P (n : ℕ) (s : ℂ) :=
  (s - 1) * (∑ i ∈ Ioc 0 n, (i : ℂ) ^ (-s)) + if n = 0 then 0 else (n : ℂ) ^ (1 - s)

private def U := Metric.ball (1 : ℂ) (3/4)

private lemma P_diff (n : ℕ) (s : ℂ) :
    HasDerivAt (P n)
      ((∑ i ∈ Ioc 0 n, (i : ℂ) ^ (-s)) +
        (s - 1) * (∑ i ∈ Ioc 0 n, (i : ℂ) ^ (-s) * Complex.log i * (-1)) +
        (if n = 0 then 0 else (n : ℂ) ^ (1 - s) * Complex.log n * (-1))) s := by
  have h := HasDerivAt.fun_sum (u := Ioc 0 n)
    (A := fun i : ℕ => fun z : ℂ => (i : ℂ) ^ (-z))
    (fun i hi => (hasDerivAt_id' s).neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (mem_Ioc.mp hi).1.ne')))
  have g := ((hasDerivAt_id' s).sub_const 1).mul h
  simp only [one_mul] at g
  unfold P
  by_cases hn : n = 0
  · simp only [if_pos hn, add_zero]; exact g
  · simp only [if_neg hn]
    exact g.add (((hasDerivAt_id' s).const_sub 1).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hn)))

private lemma P_bound (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : s ∈ U) :
    ‖P (n+1) s - P n s‖ ≤ 2 * (n : ℝ) ^ (-(5/4 : ℝ)) := by
  change s ∈ Metric.ball (1 : ℂ) (3/4) at hs
  rw [Metric.mem_ball, dist_eq_norm] at hs
  have hr := Complex.abs_re_le_norm (s - 1)
  simp only [Complex.sub_re, Complex.one_re] at hr
  have hsr : 1/4 < s.re := by linarith [neg_le_abs (s.re - 1)]
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (by intro h; simp [h] at hsr; norm_num at hsr)
  have hs2 : ‖s‖ ≤ 2 := by
    simpa using (show ‖s - 1 + 1‖ ≤ 2 by
      apply (norm_add_le ..).trans; rw [norm_one]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  simp only [P, if_neg (show n ≠ 0 by omega), Nat.succ_ne_zero, ↓reduceIte,
    sum_pos_range, sum_range_succ, Nat.cast_add, Nat.cast_one]
  by_cases h1 : s = 1
  · subst s
    simp; positivity
  let f (x : ℝ) := (x : ℂ) ^ (-s)
  let C := 2 * (n : ℝ) ^ (-(5/4 : ℝ))
  have hd : ∀ x ∈ Set.Icc (n : ℝ) (n+1), HasDerivAt f (-s * (x : ℂ) ^ (-s - 1)) x :=
    fun x hx => hasDerivAt_ofReal_cpow_const (hn0.trans_le hx.1).ne' hs0
  have hl : (n : ℝ) ≤ n+1 := by linarith
  have hint : IntervalIntegrable f MeasureTheory.volume n (n+1 : ℝ) :=
    (show ContinuousOn f (Set.uIcc (n : ℝ) (n+1)) by
      rw [Set.uIcc_of_le hl]
      exact fun x hx => (hd x hx).continuousAt.continuousWithinAt).intervalIntegrable
  have hi : ‖∫ x : ℝ in (n : ℝ)..(n+1), f (n+1) - f x‖ ≤ C := by
    have hb : ∀ x ∈ Set.Icc (n : ℝ) (n+1), ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ C := by
      intro x hx
      have hx0 := hn0.trans_le hx.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      refine mul_le_mul hs2 ?_ (by positivity) (by norm_num)
      apply le_trans (Real.rpow_le_rpow_of_exponent_le (hn'.trans hx.1) (z := -(5/4 : ℝ)) ?_)
      · exact Real.rpow_le_rpow_of_nonpos hn0 hx.1 (by norm_num)
      · simp; linarith
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (n : ℝ)) (b := (n : ℝ)+1) (C := C) (f := fun x => f (n+1) - f x) (by
        rw [Set.uIoc_of_le hl]
        intro x hx
        refine ((convex_Icc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun y hy => (hd y hy).hasDerivWithinAt) hb ⟨hx.1.le,hx.2⟩ ⟨hl,le_rfl⟩).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)]
        exact mul_le_of_le_one_right (by unfold C; positivity) (by linarith [hx.1]))
    simpa using hi
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const] at hi
  unfold f at hi
  rw [integral_cpow (Or.inr ⟨by simpa using h1, by
    rw [Set.uIcc_of_le hl]; exact fun h => hn0.not_ge h.1⟩)] at hi
  simp only [add_sub_cancel_left, one_smul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, neg_add_eq_sub] at hi
  refine le_trans (le_of_eq ?_) ((norm_mul_le (s-1) _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (by linarith : ‖s-1‖ ≤ 1)).trans hi))
  congr 1
  field_simp [sub_ne_zero.mpr (Ne.symm h1)]
  ring

private lemma P_lim : TendstoLocallyUniformlyOn P riemannZeta₁ atTop U := by
  let D (n : ℕ) (s : ℂ) := P (n+1) s - P n s
  let F (s : ℂ) := ∑' n, D n s
  have h : TendstoLocallyUniformlyOn P F atTop U := by
    have hsum := tendstoUniformlyOn_tsum_nat_eventually (f := D) (s := U)
      ((Real.summable_nat_rpow.mpr (by norm_num : -(5/4 : ℝ) < -1)).mul_left 2)
      ((eventually_ge_atTop 1).mono fun n hn => P_bound n hn)
    apply (hsum.congr _).tendstoLocallyUniformlyOn
    exact Eventually.of_forall fun n s _ => by
      simp only [D, sum_range_sub (fun k => P k s), show P 0 s = 0 by simp [P], sub_zero]
  have ho : IsOpen U := Metric.isOpen_ball
  have ha := (h.differentiableOn (Eventually.of_forall fun n s _ =>
    (P_diff n s).differentiableAt.differentiableWithinAt) ho).analyticOnNhd ho
  have h0 : (3/2 : ℂ) ∈ U := by
    rw [U, Metric.mem_ball, dist_eq_norm, show (3/2 : ℂ)-1 = 1/2 by norm_num]
    norm_num
  apply h.congr_right
  refine ha.eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd ho)
    (convex_ball (1 : ℂ) _).isPreconnected h0 ?_
  filter_upwards [ho.mem_nhds h0, Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 1 < (3/2 : ℂ).re))] with s hs hr
  change 1 < s.re at hr
  have h1 : s ≠ 1 := by intro he; simp [he] at hr
  have hz : Tendsto (fun n : ℕ => ∑ i ∈ Ioc 0 n, (i : ℂ) ^ (-s)) atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hr]
    simp only [sum_pos_range, Nat.cast_add, Nat.cast_one, Complex.cpow_neg, ← one_div]
    exact (show Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) from by
      simpa using (summable_nat_add_iff 1).mpr
        (Complex.summable_one_div_nat_cpow.mpr hr)).hasSum.tendsto_sum_nat
  have hpow : Tendsto (fun n : ℕ => (n : ℂ) ^ (1-s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [neg_sub] using (Complex.norm_cpow_eq_rpow_re_of_pos
      (show 0 < (n : ℝ) by exact_mod_cast hn) (1-s)).symm
  have ht := (hz.const_mul (s-1)).add hpow
  rw [add_zero, riemannZeta_eq_inv_sub_mul h1, mul_inv_cancel_left₀ (sub_ne_zero.mpr h1)] at ht
  refine tendsto_nhds_unique (h.tendsto_at hs) (ht.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [P, hn.ne']

private lemma sqrt_cpow {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1/2 : ℂ) = (↑(√x) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

private def K := Real.eulerMascheroniConstant + Real.log (8 * π) + π/2

-- Logarithmic derivative of the reflection factor, without dividing by zeta.
private lemma zeta_der : deriv riemannZeta (1/2) = (K : ℂ) * riemannZeta (1/2) / 2 := by
  let c : ℂ := 1/2
  have hc : c ≠ 1 := by norm_num [c]
  have hr : 0 < c.re := by norm_num [c]
  have hπ : (2 : ℂ) * π ≠ 0 := by exact_mod_cast (show (2 : ℝ) * π ≠ 0 by positivity)
  let F := fun s : ℂ =>
    2 * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)
  have hc4 : (π : ℂ) * c / 2 = ↑(π / 4) := by push_cast; unfold c; ring
  have hg : Complex.Gamma c = ↑(√π) := Complex.Gamma_one_half_eq.trans (sqrt_cpow pi_pos.le)
  have htrig : Complex.sin (π * c / 2) = Complex.cos (π * c / 2) := by
    rw [hc4, ← Complex.ofReal_sin, ← Complex.ofReal_cos, sin_pi_div_four, cos_pi_div_four]
  have hF : F c = 1 := by
    unfold F
    rw [hg, hc4, ← Complex.ofReal_cos, cos_pi_div_four, Complex.cpow_neg,
      show 2 * (π : ℂ) = ↑(2 * π) by push_cast; rfl,
      sqrt_cpow (by positivity), Real.sqrt_mul (by norm_num)]
    norm_cast
    field_simp
  have hk : (K : ℂ) = ↑Real.eulerMascheroniConstant + 2 * Complex.log 2 +
      Complex.log (2 * π) + π/2 := by
    unfold K
    rw [show (8:ℝ) * π = 2 ^ 2 * (2 * π) by ring, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2),
      Complex.ofReal_log (by positivity : (0:ℝ) ≤ 2 * π)]
    push_cast; ring
  have hdF : HasDerivAt F (-(K : ℂ)) c := by
    have d := (((((hasDerivAt_id' c).neg.const_cpow (Or.inl hπ)).const_mul 2).mul
      Complex.hasDerivAt_Gamma_one_half).mul
      ((((hasDerivAt_id' c).const_mul (π : ℂ)).div_const 2).ccos))
    apply d.congr_deriv
    conv_rhs => rw [hk, ← mul_one (-(_ + _ + _)), ← hF]
    simp only [F, Pi.mul_apply, Pi.neg_apply, hg, htrig]
    ring
  have dz := (differentiableAt_riemannZeta hc).hasDerivAt
  have hs : 1 - c = c := by unfold c; norm_num
  have dz' : HasDerivAt riemannZeta (deriv riemannZeta c) (1 - c) := by rwa [hs]
  have lhs := dz'.comp c ((hasDerivAt_id' c).const_sub 1)
  have he : (fun s : ℂ => riemannZeta (1-s)) =ᶠ[𝓝 c] fun s => F s * riemannZeta s := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hr),
      eventually_ne_nhds hc] with s hs' hn
    exact riemannZeta_one_sub (fun n h => by
      change 0 < s.re at hs'; rw [h, Complex.neg_re, Complex.natCast_re] at hs'
      linarith [Nat.cast_nonneg (α := ℝ) n]) hn
  have eq := lhs.unique ((hdF.mul dz).congr_of_eventuallyEq he)
  rw [hF] at eq
  change deriv riemannZeta c = (K : ℂ) * riemannZeta c / 2
  linear_combination -eq / 2

private lemma asymp_AB :
    Tendsto (fun n : ℕ => A n - 2 * √(n : ℝ)) atTop (𝓝 Z) ∧
    Tendsto (fun n : ℕ => B n - (2 * √(n : ℝ) * Real.log n - 4 * √(n : ℝ)))
      atTop (𝓝 (-K * Z / 2)) := by
  let c : ℂ := 1/2
  have hU : c ∈ U := by
    rw [U, Metric.mem_ball, dist_eq_norm, show c-1 = -(1/2 : ℂ) by norm_num [c]]
    norm_num
  have hc : c ≠ 1 := by norm_num [c]
  have dz := (differentiableAt_riemannZeta hc).hasDerivAt
  have he : riemannZeta₁ =ᶠ[𝓝 c] fun s => (s-1) * riemannZeta s := by
    filter_upwards [eventually_ne_nhds hc] with s hs
    rw [riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs)]
  have h := Complex.continuous_re.continuousAt.tendsto.comp (P_lim.tendsto_at hU)
  have h' := Complex.continuous_re.continuousAt.tendsto.comp ((P_lim.deriv (Eventually.of_forall fun n s _ =>
    (P_diff n s).differentiableAt.differentiableWithinAt) (show IsOpen U from Metric.isOpen_ball)
    ).tendsto_at hU)
  simp only [Function.comp_def] at h h'
  rw [he.eq_of_nhds] at h
  rw [((((hasDerivAt_id' c).sub_const 1).mul dz).congr_of_eventuallyEq he).deriv,
    show deriv riemannZeta c = _ from zeta_der] at h'
  have hp : ∀ x : ℕ, (x : ℂ) ^ (-c) = ↑(1 / √(x : ℝ)) := by
    intro x
    rw [Complex.cpow_neg, ← Complex.ofReal_natCast, sqrt_cpow (by positivity)]
    simp
  have ha (n : ℕ) : (∑ i ∈ Ioc 0 n, (i : ℂ) ^ (-c)) = (A n : ℂ) := by
    simp only [hp, A, Complex.ofReal_sum]
  have hb (n : ℕ) : (∑ i ∈ Ioc 0 n, (i : ℂ) ^ (-c) * Complex.log i * (-1)) =
      -(B n : ℂ) := by
    rw [B, Complex.ofReal_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hp, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_log (by positivity)]
    push_cast; ring
  have hn (n : ℕ) : (n : ℂ) ^ (1-c) = ↑(√(n : ℝ)) := by
    rw [show 1-c = (1/2 : ℂ) by norm_num [c], ← Complex.ofReal_natCast, sqrt_cpow (by positivity)]
  have hA : Tendsto (fun n : ℕ => A n - 2 * √(n : ℝ)) atTop (𝓝 Z) := by
    convert (h.const_mul (-2 : ℝ)).congr' _ using 1
    · congr 1
      simp [Z, c, Complex.mul_re]; ring
    filter_upwards [eventually_gt_atTop 0] with n n0
    rw [P, ha, if_neg n0.ne', hn]
    simp [c, Complex.mul_re]; ring
  refine ⟨hA, ?_⟩
  convert ((h'.sub hA).const_mul 2).congr' _ using 1
  · congr 1
    simp [Z, c, Complex.mul_re, Complex.mul_im]; ring
  filter_upwards [eventually_gt_atTop 0] with n n0
  simp only [(P_diff n c).deriv, ha, hb, if_neg n0.ne', hn]
  simp [c, Complex.mul_re, Complex.log_re]; ring

private lemma tail_asymp {f g : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hg : Tendsto g atTop atTop)
    (hr : Tendsto (fun n => g n / g (n+1)) atTop (𝓝 1))
    (h : ∀ n : ℕ, 0 < n →
      1 / (2 * g (n+1)) - 1 / (2 * g (n+2)) ≤ f n - f (n+1) ∧
      f n - f (n+1) ≤ 1 / (2 * g n) - 1 / (2 * g (n+1))) :
    Tendsto (fun n => g n * (f n - L)) atTop (𝓝 (1/2)) := by
  let u (n : ℕ) := 1 / (2 * g n)
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u, div_mul_eq_div_div] using
      (tendsto_const_nhds (x := (1:ℝ)/2)).div_atTop hg
  have ha : AntitoneOn (fun n => f n - u (n+1)) (Set.Ici 1) := by
    refine antitoneOn_of_succ_le Set.ordConnected_Ici fun n _ hn _ => ?_
    change f (n+1) - 1 / (2 * g (n+2)) ≤ f n - 1 / (2 * g (n+1))
    linarith [(h n hn).1]
  have hb : MonotoneOn (fun n => f n - u n) (Set.Ici 1) := by
    refine monotoneOn_of_le_succ Set.ordConnected_Ici fun n _ hn _ => ?_
    change f n - 1 / (2 * g n) ≤ f (n+1) - 1 / (2 * g (n+1))
    linarith [(h n hn).2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr.div_const 2) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hg.eventually (eventually_gt_atTop 0)] with n hn hgn
    have he : L - 0 ≤ f n - u (n+1) := le_of_tendsto
      (hf.sub (hu.comp (tendsto_add_atTop_nat 1)))
      ((eventually_ge_atTop n).mono fun m hm => ha hn (hn.trans hm) hm)
    rw [show g n / g (n+1) / 2 = g n * u (n+1) by unfold u; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hgn.le
  · filter_upwards [eventually_ge_atTop 1, hg.eventually (eventually_gt_atTop 0)] with n hn hgn
    have he : f n - u n ≤ L - 0 := ge_of_tendsto (hf.sub hu)
      ((eventually_ge_atTop n).mono fun m hm => hb hn (hn.trans hm) hm)
    exact (mul_le_mul_of_nonneg_left (by linarith : f n - L ≤ u n) hgn.le).trans_eq
      (by unfold u; field_simp)

private lemma ratio_nat : Tendsto (fun n : ℕ => (n : ℝ) / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  rw [sub_zero] at h
  apply h.congr
  intro n; push_cast; field_simp; ring

private lemma A_tail :
    Tendsto (fun n : ℕ => √(n : ℝ) * (A n - 2 * √(n : ℝ) - Z)) atTop (𝓝 (1/2)) := by
  apply tail_asymp asymp_AB.1 (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  · simpa [Real.sqrt_div (Nat.cast_nonneg _)] using ratio_nat.sqrt
  intro n hn
  rw [show A (n+1) = A n + 1 / √((n+1 : ℕ) : ℝ) by
    unfold A; rw [sum_Ioc_succ_top (Nat.zero_le n)]]
  simp only [Function.comp_apply]
  push_cast
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : b^2 = a^2 + 1) :
      2 * b - 2 * a - 1/b = 1 / (b * (a+b)^2) := by
    field_simp
    linear_combination (2*a*b + 2*b^2 + 1) * hs
  have he := aux √(n : ℝ) √(n+1 : ℝ) (by positivity) (by positivity)
    (by rw [sq_sqrt (by positivity), sq_sqrt (by positivity)])
  have diff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : b^2 = a^2 + 1) :
      1/(2*a) - 1/(2*b) = 1/(2*a*b*(a+b)) := by
    field_simp; nlinarith
  rw [diff √(n+1 : ℝ) √(n+2 : ℝ) (by positivity) (by positivity)
    (by rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]; ring),
    diff √(n : ℝ) √(n+1 : ℝ) (by positivity) (by positivity)
    (by rw [sq_sqrt (by positivity), sq_sqrt (by positivity)])]
  have h1 := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
  have h2 := Real.sqrt_le_sqrt (show (n:ℝ)+1 ≤ n+2 by linarith)
  have h3 : 0 < √(n:ℝ) := by positivity
  rw [show A n - 2 * √(n:ℝ) - (A n + 1 / √(n+1:ℝ) - 2 * √(n+1:ℝ)) =
    1 / (√(n+1:ℝ) * (√(n:ℝ)+√(n+1:ℝ))^2) by linarith]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    rw [sq, show 2 * √(n+1:ℝ) * √(n+2:ℝ) = √(n+1:ℝ) * (2 * √(n+2:ℝ)) by ring, mul_assoc]
    gcongr; linarith
  · apply one_div_le_one_div_of_le (by positivity)
    rw [sq, ← mul_assoc]
    gcongr 1; nlinarith

private lemma log_bounds (x : ℝ) (hx : 1 ≤ x) :
    2*(x-1)/(x+1) ≤ Real.log x ∧ Real.log x ≤ (x - 1/x)/2 := by
  have aux (f d : ℝ → ℝ) (hf : ∀ y : ℝ, 0 < y → HasDerivAt f (d y) y)
      (hd : ∀ y : ℝ, 0 < y → 0 ≤ d y) : f 1 ≤ f x := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => hd y (interior_subset hy)) (by norm_num)
      (Set.mem_Ioi.mpr (zero_lt_one.trans_le hx)) hx
  have hl := aux (fun y => Real.log y - 2*(y-1)/(y+1))
    (fun y => y⁻¹ - (2 * 1 * (y+1) - 2*(y-1)*1)/(y+1)^2)
    (fun y hy => (Real.hasDerivAt_log hy.ne').sub
      ((((hasDerivAt_id' y).sub_const 1).const_mul 2).div
        ((hasDerivAt_id' y).add_const 1) (by dsimp; positivity)))
    (fun y hy => by field_simp; nlinarith [sq_nonneg (y-1)])
  have hu := aux (fun y => (y - 1/y)/2 - Real.log y)
    (fun y => (1 - (0*y - 1*1)/y^2)/2 - y⁻¹)
    (fun y hy => (((hasDerivAt_id' y).sub
      ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id' y) hy.ne')).div_const 2).sub
        (Real.hasDerivAt_log hy.ne'))
    (fun y hy => by field_simp; nlinarith [sq_nonneg (y-1)])
  simpa [sub_nonneg] using And.intro hl hu

private lemma H_tail :
    Tendsto (fun n : ℕ => (n : ℝ) * ((harmonic n : ℝ) - Real.log n -
      Real.eulerMascheroniConstant)) atTop (𝓝 (1/2)) := by
  apply tail_asymp Real.tendsto_harmonic_sub_log tendsto_natCast_atTop_atTop ratio_nat
  intro n hn
  rw [harmonic_succ]; push_cast
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := log_bounds ((n+1 : ℝ)/n) (by rw [le_div_iff₀ hn0]; linarith)
  rw [Real.log_div (by positivity) hn0.ne'] at hl hu
  constructor
  · have h : 1 / (2*((n:ℝ)+1)) - 1 / (2*(n+2)) + (n+1:ℝ)⁻¹ ≤
        2*((n+1:ℝ)/n-1)/((n+1:ℝ)/n+1) := by field_simp; linarith
    linarith
  · have h : (((n+1:ℝ)/n) - 1/((n+1:ℝ)/n))/2 =
        1 / (2*(n:ℝ)) - 1 / (2*(n+1)) + (n+1:ℝ)⁻¹ := by field_simp; ring
    linarith

-- A periodic primitive gives two one-sided estimates even at jumps.
private def saw (x : ℝ) := 2 * Int.fract x - 1
private def pot (x : ℝ) := Int.fract x ^ 2 - Int.fract x

private lemma saw_bound (x : ℝ) : |saw x| ≤ 1 := by
  unfold saw; rw [abs_le]; constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

private lemma pot_bound (x : ℝ) : |pot x| ≤ 1 := by
  unfold pot; rw [abs_le]; constructor <;> nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]

private lemma pot_step (x y δ : ℝ) (j : ℤ) (hδ : |δ| ≤ 1)
    (he : |y - x - j - δ| ≤ δ^2) : pot y - pot x ≤ δ * saw x + 5 * δ^2 := by
  let d := y - x - j
  have hd : |d| ≤ 2 * |δ| := by
    have ht : |d-δ| ≤ δ^2 := he
    nlinarith [abs_sub_abs_le_abs_sub d δ, abs_nonneg δ, sq_abs δ]
  have hds : d^2 ≤ 4 * δ^2 := by nlinarith [sq_abs d, sq_abs δ, abs_nonneg d]
  have hp : pot y ≤ (Int.fract x + d)^2 - (Int.fract x + d) := by
    have hy : Int.fract (Int.fract x + d) = Int.fract y := by
      rw [show Int.fract x + d = y - j - ↑⌊x⌋ by unfold d Int.fract; ring,
        Int.fract_sub_intCast, Int.fract_sub_intCast]
    unfold pot
    have hn : Int.fract y ^ 2 - Int.fract y ≤ 0 := by
      nlinarith [Int.fract_nonneg y, Int.fract_lt_one y]
    by_cases h : 0 ≤ Int.fract x + d ∧ Int.fract x + d < 1
    · rw [← hy, Int.fract_eq_self.mpr h]
    push Not at h
    by_cases h' : 0 ≤ Int.fract x + d
    · nlinarith [h h']
    · nlinarith [sq_nonneg (Int.fract x + d)]
  have ht : (d-δ) * saw x ≤ δ^2 := (le_abs_self _).trans (by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (saw_bound x)).trans he)
  unfold pot saw at *
  linarith

private lemma sum_bound (f : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (h : ∀ i < n, |f i| ≤ b) : |∑ i ∈ range n, f i| ≤ n * b := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_card_nsmul (range n) (fun i => |f i|) b
    (fun i hi => h i (mem_range.mp hi))

private lemma shift_sum (f : ℕ → ℝ) (h : ∀ i, |f i| ≤ 1) (n k : ℕ) :
    |(∑ i ∈ range n, f (k+i)) - ∑ i ∈ range n, f i| ≤ 2 * k := by
  have he : (∑ i ∈ range n, f (k+i)) - ∑ i ∈ range n, f i =
      (∑ i ∈ range k, f (n+i)) - ∑ i ∈ range k, f i := by
    have hu := sum_range_add f k n
    rw [add_comm k n] at hu
    linarith [hu, sum_range_add f n k]
  rw [he]
  refine (abs_sub _ _).trans ?_
  linarith [sum_bound f k 1 (fun i _ => h i),
    sum_bound (fun i => f (n+i)) k 1 (fun i _ => h _)]

private def avg (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range n, f i) / n

private lemma avg_bound (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, |f i| ≤ 1) :
    |avg n f| ≤ 1 := by
  by_cases hn : n = 0
  · simp [avg, hn]
  rw [avg, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < n)]
  simpa using sum_bound f n 1 (fun i _ => h i)

private lemma local_bound (x : ℕ → ℝ) (m k : ℕ) (j : ℤ) (δ : ℝ)
    (hδ : |δ| ≤ 1) (he : ∀ i < m, |x (k+i) - x i - j - δ| ≤ δ^2) :
    |δ * ∑ i ∈ range m, saw (x i)| ≤ 4*k + m * (5 * δ^2) := by
  have h1 := sum_le_sum (s := range m) fun i hi =>
    pot_step (x i) (x (k+i)) δ j hδ (he i (mem_range.mp hi))
  have h2 := sum_le_sum (s := range m) fun i hi =>
    pot_step (x (k+i)) (x i) (-δ) (-j) (by rwa [abs_neg]) (by
      rw [Int.cast_neg, show x i - x (k+i) - -↑j - -δ = -(x (k+i) - x i - j - δ) by ring,
        abs_neg, neg_sq]; exact he i (mem_range.mp hi))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, neg_sq] at h1 h2
  have hp := abs_le.mp (shift_sum (fun i => pot (x i)) (fun i => pot_bound _) m k)
  have hs := mul_le_of_le_one_left (abs_nonneg _) hδ
    (b := |(∑ i ∈ range m, saw (x (k+i))) - ∑ i ∈ range m, saw (x i)|)
  rw [← abs_mul] at hs
  have ht := abs_le.mp (hs.trans (shift_sum (fun i => saw (x i)) (fun i => saw_bound _) m k))
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma local_avg (x : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (a : ℝ) (ha : Irrational a)
    (hd : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
      ∀ i < m n, |x n (k+i) - x n i - k * a| < ε) :
    Tendsto (fun n => avg (m n) (fun i => saw (x n i))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hr'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show 0 < min 1 (ε/7) by positivity)))).exists
  obtain ⟨k, hk, _, hk'⟩ := Real.exists_nat_abs_mul_sub_round_le a hr
  let j := round (k*a)
  let δ := k*a - j
  have hz : 0 < |δ| := abs_pos.mpr (sub_ne_zero.mpr ((ha.natCast_mul hk.ne').ne_int j))
  have hδ : |δ| < min 1 (ε/7) := hk'.trans_lt hr'
  have hp : 0 < δ^2 := sq_pos_of_ne_zero (abs_pos.mp hz)
  filter_upwards [hd k _ hp, (tendsto_natCast_atTop_atTop.comp hm).eventually
    (eventually_gt_atTop (4 * (k:ℝ) / δ^2))] with n hn hmn
  change 4 * (k:ℝ) / δ^2 < m n at hmn
  have hm' : 0 < (m n:ℝ) := lt_of_le_of_lt (by positivity) hmn
  have hb := local_bound (x n) (m n) k j δ (lt_min_iff.mp hδ).1.le (by
    intro i hi
    rw [show x n (k+i) - x n i - j - δ = x n (k+i) - x n i - k * a by unfold δ; ring]
    exact (hn i hi).le)
  rw [Real.dist_eq, sub_zero, avg, abs_div, Nat.abs_cast, div_lt_iff₀ hm',
    ← mul_lt_mul_iff_right₀ hz, ← abs_mul]
  refine hb.trans_lt ?_
  have hl : 6 * δ^2 < |δ| * ε := by nlinarith [(lt_min_iff.mp hδ).2, sq_abs δ]
  linarith [(div_lt_iff₀ hp).mp hmn, mul_lt_mul_of_pos_right hl hm']

private lemma sqrt_top : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma cut_top : Tendsto Nat.sqrt atTop atTop := by
  simpa [Function.comp_def, Real.nat_floor_real_sqrt_eq_nat_sqrt] using
    tendsto_nat_floor_atTop.comp sqrt_top

private lemma cut_ratio :
    Tendsto (fun N : ℕ => (N.sqrt : ℝ) / √(N:ℝ)) atTop (𝓝 1) := by
  simpa [Function.comp_def, Real.nat_floor_real_sqrt_eq_nat_sqrt] using
    tendsto_nat_floor_div_atTop.comp sqrt_top

private lemma short_ratio :
    Tendsto (fun N : ℕ => (N.sqrt : ℝ) / (N:ℝ)) atTop (𝓝 0) := by
  refine (cut_ratio.div_atTop sqrt_top).congr ?_
  intro N
  rw [div_div, Real.mul_self_sqrt (by positivity)]

private def phase (N i : ℕ) := (N:ℝ) / (↑i+1)

-- Within a moving window of length floor(sqrt m), m=floor(sqrt N),
-- the phase increments converge uniformly to those of an irrational rotation a.e.
private lemma window (t : ℝ) (ht : 0 < t) (ha : Irrational (-1/(t*t))) :
    Tendsto (fun N : ℕ => avg N.sqrt.sqrt
      (fun i => saw (phase N (⌊t * N.sqrt⌋₊ + i)))) atTop (𝓝 0) := by
  apply local_avg (fun N i => phase N (⌊t * N.sqrt⌋₊ + i)) _
    (cut_top.comp cut_top) _ ha
  intro k ε hε
  let l : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 {p | p.2 < p.1.sqrt.sqrt}
  have hn : Tendsto Prod.fst l atTop := tendsto_comap.mono_left inf_le_left
  have hi : ∀ᶠ p in l, p.2 < p.1.sqrt.sqrt :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have hm := cut_top.comp hn
  have hm' : Tendsto (fun p : ℕ × ℕ => (p.1.sqrt:ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hsmall : Tendsto (fun p : ℕ × ℕ => (p.2:ℝ)/p.1.sqrt) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (short_ratio.comp hm)
    filter_upwards [hi] with p hp
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp.le) (by positivity)
  let b (p : ℕ × ℕ) := (⌊t * p.1.sqrt⌋₊:ℝ) + p.2 + 1
  have hb : Tendsto (fun p => b p / p.1.sqrt) l (𝓝 t) := by
    have hu := (((tendsto_nat_floor_mul_div_atTop ht.le).comp hm').add hsmall).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hm')
    simpa [b, add_div, Function.comp_def] using hu
  have hb' : Tendsto (fun p => (b p + k) / p.1.sqrt) l (𝓝 t) := by
    simpa only [add_zero, add_div] using hb.add ((tendsto_const_nhds (x := (k:ℝ))).div_atTop hm')
  have hq := ((cut_ratio.comp hn).pow 2).inv₀ (by norm_num)
  have hlim : Tendsto (fun p : ℕ × ℕ =>
      phase p.1 (⌊t * p.1.sqrt⌋₊ + (k+p.2)) - phase p.1 (⌊t * p.1.sqrt⌋₊ + p.2))
      l (𝓝 (k * (-1/(t*t)))) := by
    have hu := (hq.const_mul (-(k:ℝ))).div (hb'.mul hb) (by positivity)
    rw [show -(k:ℝ) * (1^2 : ℝ)⁻¹ / (t*t) = k * (-1/(t*t)) by ring] at hu
    refine hu.congr' ?_
    filter_upwards [hm'.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_gt_atTop 0)] with p hp hp'
    dsimp only [Function.comp_apply, Pi.div_apply, phase, b]
    push_cast
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  have he := Metric.tendsto_nhds.mp hlim ε hε
  rw [eventually_inf_principal, eventually_comap] at he
  filter_upwards [he] with N hN i hi'
  simpa only [Real.dist_eq] using hN (N,i) rfl hi'

open MeasureTheory

private lemma avg_integral (f : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) :
    (∫ t in Set.Ioc (0:ℝ) 1, f ⌊t*n⌋₊) = avg n f := by
  have he (k : ℕ) : ∀ᵐ x : ℝ, x ∈ Set.uIoc (k:ℝ) ↑(k+1 : ℕ) → f ⌊x⌋₊ = f k := by
    filter_upwards [(Set.countable_singleton (↑(k+1 : ℕ) : ℝ)).ae_notMem volume] with x hx h
    rw [Set.uIoc_of_le (by norm_cast; omega)] at h
    congr 1
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h.1.le)).mpr
      ⟨h.1.le, by simpa using lt_of_le_of_ne h.2 (show x ≠ ↑(k+1 : ℕ) from hx)⟩
  have hint (k : ℕ) : IntervalIntegrable (fun x : ℝ => f ⌊x⌋₊) volume (↑k) ↑(k+1 : ℕ) :=
    (intervalIntegrable_const (c := f k)).congr_ae
      (EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr (he k)))
  rw [← intervalIntegral.integral_of_le zero_le_one,
    show (fun t : ℝ => f ⌊t*n⌋₊) = fun t : ℝ => f ⌊(n:ℝ)*t⌋₊ by ext; rw [mul_comm],
    intervalIntegral.integral_comp_mul_left (fun x => f ⌊x⌋₊) (Nat.cast_ne_zero.mpr hn),
    mul_zero, mul_one]
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (i:ℝ))
    (n := n) (fun k _ => hint k)
  rw [Nat.cast_zero] at h
  rw [← h, smul_eq_mul, avg, div_eq_inv_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_congr_ae (g := fun _ => f k) (he k), intervalIntegral.integral_const]
  simp

private lemma avg_shift (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    |avg n (fun i => avg m (fun k => f (i+k))) - avg n f| ≤ 2*m/n := by
  unfold avg
  simp_rw [← sum_div]
  rw [sum_comm]
  have he : |(∑ k ∈ range m, ((∑ i ∈ range n, f (i+k)) - ∑ i ∈ range n, f i))| ≤
      (m:ℝ) * (2*m) := by
    apply sum_bound
    intro k hk
    simp_rw [add_comm _ k]
    exact (shift_sum f hf n k).trans (by gcongr)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at he
  rw [← sub_div, abs_div, Nat.abs_cast, ← div_mul_cancel₀ (∑ i ∈ range n, f i)
    (Nat.cast_ne_zero.mpr hm.ne')]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div, ← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0:ℝ) < m)]
  simpa [mul_comm] using he

private lemma saw_avg :
    Tendsto (fun N : ℕ => avg N.sqrt (fun i => saw (phase N i))) atTop (𝓝 0) := by
  let w (N i : ℕ) := avg N.sqrt.sqrt (fun k => saw (phase N (i+k)))
  let F (N : ℕ) (t : ℝ) := w N ⌊t*N.sqrt⌋₊
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have he : ∀ᵐ t ∂μ, Tendsto (fun N => F N t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1)),
      (Set.countable_range (fun q : ℚ => √(-(q:ℝ)⁻¹))).ae_notMem μ] with t ht ht'
    apply window t ht.1
    rintro ⟨q, hq⟩
    apply ht'
    refine ⟨q, ?_⟩
    dsimp only
    rw [hq, show -(-1/(t*t))⁻¹ = t*t by rw [inv_div]; ring, Real.sqrt_mul_self ht.1.le]
  have hw : Tendsto (fun N => avg N.sqrt (w N)) atTop (𝓝 0) := by
    have hu := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
      (f := fun _ => 0) (fun _ => 1)
      (fun N => ((measurable_of_countable (w N)).comp
        (Nat.measurable_floor.comp (measurable_id.mul_const (N.sqrt:ℝ)))).aestronglyMeasurable)
      (integrable_const _) (fun N => Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; exact avg_bound _ _ (fun _ => saw_bound _)) he
    rw [integral_zero] at hu
    refine hu.congr' ?_
    filter_upwards [cut_top.eventually (eventually_gt_atTop 0)] with N hN
    exact avg_integral (w N) _ hN.ne'
  have hb := (short_ratio.comp cut_top).const_mul 2
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hw.sub hb)
    (by simpa only [add_zero] using hw.add hb) ?_ ?_ <;>
    filter_upwards [cut_top.eventually (eventually_gt_atTop 0),
      (cut_top.comp cut_top).eventually (eventually_gt_atTop 0)] with N hn hm <;>
    have hg := abs_le.mp (avg_shift (fun i => saw (phase N i)) (fun i => saw_bound _)
      _ _ hn hm) <;>
    simp only [Function.comp_apply, w, ← mul_div_assoc] at * <;> linarith

private def W (x : ℝ) := √x * (A ⌊x⌋₊ - 2 * √x - Z)

private lemma W_tail :
    Tendsto (fun x => W x + saw x / 2) atTop (𝓝 0) := by
  have hr : Tendsto (fun x : ℝ => √(⌊x⌋₊:ℝ) / √x) atTop (𝓝 1) := by
    simpa [Real.sqrt_div (Nat.cast_nonneg _)] using
      (tendsto_nat_floor_div_atTop (R := ℝ)).sqrt
  have ha := (A_tail.comp (tendsto_nat_floor_atTop (α := ℝ))).div hr one_ne_zero
  have hd : Tendsto (fun x : ℝ => 1 - 2 / (1 + √(⌊x⌋₊:ℝ) / √x)) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (2:ℝ))).div (hr.const_add 1)
      (by norm_num)).const_sub 1
    norm_num at h
    exact h
  have hf : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖Int.fract x‖) :=
    isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact (Int.fract_lt_one x).le)
  have h := (ha.sub_const (1/2)).add (isBoundedUnder_le_mul_tendsto_zero (f := Int.fract) hf hd)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    tendsto_nat_floor_atTop.eventually (eventually_gt_atTop 0)] with x hx hm
  have hf' : Int.fract x = x - (⌊x⌋₊:ℝ) := by
    unfold Int.fract; rw [← Int.natCast_floor_eq_floor hx.le, Int.cast_natCast]
  simp only [W, saw, hf']
  have h1 : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast hm
  have hid : (x - (⌊x⌋₊:ℝ)) * (2 / (1 + √(⌊x⌋₊:ℝ) / √x)) =
      2 * √x * (√x - √(⌊x⌋₊:ℝ)) := by
    field_simp
    nlinarith [sq_sqrt hx.le, sq_sqrt h1.le]
  rw [mul_sub (x - (⌊x⌋₊:ℝ)) 1, hid]
  field_simp
  ring

private lemma W_sum :
    Tendsto (fun N : ℕ =>
      (∑ i ∈ Ioc 0 N.sqrt, W ((N:ℝ)/i)) / √(N:ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun N : ℕ => avg N.sqrt
      (fun i => W (phase N i) + saw (phase N i) / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨c, hc⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp W_tail (ε/2) (by positivity))
    filter_upwards [(tendsto_natCast_atTop_atTop.comp cut_top).eventually
      (eventually_ge_atTop c), cut_top.eventually (eventually_gt_atTop 0)] with N hN hn
    rw [Real.dist_eq, sub_zero, avg, abs_div, Nat.abs_cast, div_lt_iff₀ (by positivity)]
    apply lt_of_le_of_lt (sum_bound _ _ (ε/2) ?_) (by nlinarith [show (0:ℝ)< N.sqrt by positivity])
    intro i hi
    have hp : c ≤ phase N i := by
      refine le_trans hN ((le_div_iff₀ (by positivity : (0:ℝ) < i+1)).mpr ?_)
      change (N.sqrt:ℝ) * (↑i + 1) ≤ N
      exact_mod_cast (Nat.mul_le_mul_left _ hi).trans (Nat.sqrt_le N)
    simpa [Real.dist_eq] using (hc _ hp).le
  have h := (he.sub (saw_avg.div_const 2)).mul cut_ratio
  norm_num at h
  refine h.congr' ?_
  filter_upwards [cut_top.eventually (eventually_gt_atTop 0)] with N hn
  simp only [avg, phase, sum_pos_range, Nat.cast_add, Nat.cast_one,
    sum_add_distrib, ← sum_div]
  field_simp
  ring

private def D (N : ℕ) :=
  ∑ n ∈ Ioc 0 N, ((Nat.divisors n).card : ℝ) / √(n:ℝ)

private lemma hyperbola (N : ℕ) :
    D N = 2 * (∑ i ∈ Ioc 0 N.sqrt, 1 / √(i:ℝ) * A (N/i)) - A N.sqrt ^ 2 := by
  let f : ArithmeticFunction ℝ := ⟨fun i => 1 / √(i:ℝ), by simp⟩
  let F (i j : ℕ) := if i*j ≤ N then f i * f j else 0
  have hf (n : ℕ) : (f*f) n = ((Nat.divisors n).card : ℝ) / √(n:ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * f j)]
    calc
      _ = ∑ _i ∈ n.divisors, 1 / √(n:ℝ) := by
        apply sum_congr rfl
        intro i hi
        change 1 / √(i:ℝ) * (1 / √(↑(n/i):ℝ)) = _
        rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul (by positivity), ← Nat.cast_mul,
          Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1]
      _ = _ := by simp [div_eq_mul_inv]
  have hm := Nat.sqrt_le_self N
  have hsplit (i : ℕ) := sum_Ioc_consecutive (F i) (Nat.zero_le N.sqrt) hm
  have hsym (i j : ℕ) : F i j = F j i := by simp [F, Nat.mul_comm i j, mul_comm (f i) (f j)]
  have hstrip : (∑ i ∈ Ioc 0 N.sqrt, ∑ j ∈ Ioc 0 N, F i j) =
      ∑ i ∈ Ioc 0 N.sqrt, 1 / √(i:ℝ) * A (N/i) := by
    refine sum_congr rfl fun i hi => ?_
    have hi0 := (mem_Ioc.mp hi).1
    unfold F A
    rw [← sum_filter, show (Ioc 0 N).filter (fun j => i*j ≤ N) = Ioc 0 (N/i) by
      ext j
      simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hi0, Nat.mul_comm j i]
      have hh : i*j ≤ N → j ≤ N := fun h =>
        (Nat.le_mul_of_pos_left j hi0).trans h
      tauto, ← mul_sum]
    rfl
  have hsq : (∑ i ∈ Ioc 0 N.sqrt, ∑ j ∈ Ioc 0 N.sqrt, F i j) = A N.sqrt ^ 2 := by
    change _ = (∑ i ∈ Ioc 0 N.sqrt, f i) ^ 2
    rw [sq, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => if_pos
      ((Nat.mul_le_mul (mem_Ioc.mp hi).2 (mem_Ioc.mp hj).2).trans (Nat.sqrt_le N))
  have hrect : (∑ i ∈ Ioc N.sqrt N, ∑ j ∈ Ioc 0 N, F i j) =
      ∑ i ∈ Ioc 0 N.sqrt, ∑ j ∈ Ioc N.sqrt N, F i j := by
    rw [sum_comm (s := Ioc 0 N.sqrt)]
    refine sum_congr rfl fun i hi => ?_
    rw [← hsplit, sum_eq_zero (s := Ioc N.sqrt N) (f := F i) (by
      intro j hj
      exact if_neg (not_le.mpr ((Nat.lt_succ_sqrt N).trans_le
        (Nat.mul_le_mul (mem_Ioc.mp hi).1 (mem_Ioc.mp hj).1)))), add_zero]
    exact sum_congr rfl fun j _ => hsym i j
  have he := sum_congr (s₁ := Ioc 0 N.sqrt) rfl (fun i _ => hsplit i)
  rw [sum_add_distrib, hsq, hstrip] at he
  rw [D, ← show (∑ n ∈ Ioc 0 N, (f*f) n) = _ from sum_congr rfl (fun n _ => hf n),
    ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter, sum_filter, sum_product]
  change (∑ i ∈ Ioc 0 N, ∑ j ∈ Ioc 0 N, F i j) = _
  rw [← sum_Ioc_consecutive _ (Nat.zero_le N.sqrt) hm, hstrip, hrect]
  linarith

private lemma strip (N : ℕ) (hN : 0 < N) :
    (∑ i ∈ Ioc 0 N.sqrt, 1 / √(i:ℝ) * A (N/i)) =
      2 * √(N:ℝ) * (harmonic N.sqrt : ℝ) + Z * A N.sqrt +
        (∑ i ∈ Ioc 0 N.sqrt, W ((N:ℝ)/i)) / √(N:ℝ) := by
  rw [harmonic_eq_sum_Icc, show Icc 1 N.sqrt = Ioc 0 N.sqrt by ext; simp; omega]
  push_cast
  rw [A, mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi0 : 0 < (i:ℝ) := by exact_mod_cast (mem_Ioc.mp hi).1
  rw [W, Nat.floor_div_eq_div, Real.sqrt_div (by positivity)]
  field_simp
  ring_nf
  simp [sq_sqrt hi0.le]

private lemma D_form (N : ℕ) (hN : 0 < N) :
    D N = 4 * √(N:ℝ) * (harmonic N.sqrt : ℝ) + Z^2 - (A N.sqrt - Z)^2 +
      2 * ((∑ i ∈ Ioc 0 N.sqrt, W ((N:ℝ)/i)) / √(N:ℝ)) := by
  rw [hyperbola, strip N hN]
  ring

private lemma square_tail :
    Tendsto (fun n : ℕ => (A n - Z)^2 - 4 * n) atTop (𝓝 2) := by
  have ht := ((asymp_AB.1.sub_const Z).pow 2).add (A_tail.const_mul 4)
  norm_num at ht
  refine ht.congr fun n => ?_
  linear_combination -4 * sq_sqrt (Nat.cast_nonneg (α := ℝ) n)

private lemma cut_log :
    Tendsto (fun N : ℕ => √(N:ℝ) * (Real.log N.sqrt - Real.log N / 2) +
      √(N:ℝ) - N.sqrt) atTop (𝓝 0) := by
  have hu : Tendsto (fun N : ℕ => -1 / (N.sqrt:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp cut_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_ ?_
  · filter_upwards [cut_top.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with N hn hN
    have hm : 0 < (N.sqrt:ℝ) := by positivity
    have hr : 0 < √(N:ℝ) := by positivity
    have hf := (Nat.floor_eq_iff (Real.sqrt_nonneg (N:ℝ))).mp
      Real.nat_floor_real_sqrt_eq_nat_sqrt
    rw [← Real.log_sqrt (by positivity), ← Real.log_div hm.ne' hr.ne']
    have he := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (div_pos hm hr)) hr.le
    rw [inv_div] at he
    refine le_trans ?_ (sub_le_sub (add_le_add he le_rfl) le_rfl)
    field_simp
    nlinarith [hf.1, hf.2]
  · filter_upwards [cut_top.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with N hn hN
    have hm : 0 < (N.sqrt:ℝ) := by positivity
    have hr : 0 < √(N:ℝ) := by positivity
    rw [← Real.log_sqrt (by positivity), ← Real.log_div hm.ne' hr.ne']
    have he := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hm hr)) hr.le
    rw [mul_sub, mul_div_cancel₀ _ hr.ne'] at he
    linarith

private lemma D_tail :
    Tendsto (fun N : ℕ => D N - (2 * √(N:ℝ) * Real.log N - 4 * √(N:ℝ)) -
      4 * √(N:ℝ) * Real.eulerMascheroniConstant) atTop (𝓝 (Z^2)) := by
  have hh : Tendsto (fun N : ℕ => √(N:ℝ) *
      ((harmonic N.sqrt:ℝ) - Real.log N.sqrt - Real.eulerMascheroniConstant))
      atTop (𝓝 (1/2)) := by
    have h := (H_tail.comp cut_top).div cut_ratio one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [cut_top.eventually (eventually_gt_atTop 0)] with N hn
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp
  have h := (((((hh.const_mul 4).add_const (Z^2)).sub (square_tail.comp cut_top)).add
    (cut_log.const_mul 4)).add (W_sum.const_mul 2))
  rw [show 4 * (1/2:ℝ) + Z^2 - 2 + 4*0 + 2*0 = Z^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, D_form N hN]
  ring

theorem solution:
    Filter.Tendsto
      (fun N : ℕ =>
        ∑ n ∈ Finset.Icc 1 N,
          (((Nat.divisors n).card : ℝ) - 2 * Real.eulerMascheroniConstant - Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
      Filter.atTop
      (nhds ((riemannZeta (1 / 2 : ℂ)).re ^ 2 - ((riemannZeta (1 / 2 : ℂ)).re * (3 / 2 * Real.eulerMascheroniConstant - Real.pi / 4 - Real.log (8 * Real.pi) / 2)))) := by
  have h := (D_tail.sub (asymp_AB.1.const_mul (2 * Real.eulerMascheroniConstant))).sub asymp_AB.2
  convert h.congr _ using 1
  · congr 1
    unfold K Z
    ring
  intro N
  rw [show Icc 1 N = Ioc 0 N by ext; simp; omega]
  have he : (∑ i ∈ Ioc 0 N, 2 * Real.eulerMascheroniConstant / √(i:ℝ)) =
      2 * Real.eulerMascheroniConstant * A N := by
    rw [A, mul_sum]
    simp only [mul_one_div]
  simp only [sub_div, sum_sub_distrib, he, D, B]
  ring
