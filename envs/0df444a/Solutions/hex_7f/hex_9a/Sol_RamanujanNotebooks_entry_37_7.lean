-- Prove2me | solution 1 for RamanujanNotebooks.entry_37_7
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:57:00.616771+00:00
-- url     : https://prove2.me/submissions/2bda3849-3d5f-4139-8a6d-e5d10db5d51c

import Mathlib

noncomputable section
open Filter hiding ker
open Complex Set MeasureTheory Asymptotics Topology
open scoped Real FourierTransform

set_option maxHeartbeats 800000

private def lap (n z : ℂ) (x : ℝ) := (x : ℂ) ^ (n - 1) * exp (-(z * x))

private lemma norm_lap (n z : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖lap n z x‖ = x ^ (n.re - 1) * Real.exp (-(z.re * x)) := by
  simp [lap, norm_cpow_eq_rpow_re_of_pos hx, norm_exp]

private lemma real_lap_int {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s * Real.exp (-(b * x))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hs (p := 1) one_pos hb

private lemma lap_int {n z : ℂ} (hn : 0 < n.re) (hz : 0 < z.re) :
    IntegrableOn (lap n z) (Ioi 0) := by
  refine (real_lap_int hz (s := n.re - 1) (by linarith)).mono' ?_ ?_
  · unfold lap; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (norm_lap n z hx).le

-- Continue the real Laplace integral to the open right half-plane.
private lemma lap_eval {n z : ℂ} (hn : 0 < n.re) (hz : 0 < z.re) :
    (∫ x in Ioi 0, lap n z x) = Gamma n * z ^ (-n) := by
  let U := {w : ℂ | 0 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun w => ∫ x in Ioi 0, lap n w x) U := by
    intro w hw
    change 0 < w.re at hw
    have hs : {v : ℂ | w.re / 2 < v.re} ∈ 𝓝 w :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp; linarith)
    let D := fun v : ℂ => fun x : ℝ => lap n v x * (-(x : ℂ))
    have hb : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ∀ v : ℂ, w.re / 2 < v.re →
        ‖D v x‖ ≤ x ^ n.re * Real.exp (-(w.re / 2 * x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 0 < x at hx
      intro v hv
      dsimp only [D]
      rw [norm_mul, norm_lap n v hx, norm_neg, norm_real, Real.norm_of_nonneg hx.le,
        mul_right_comm, Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']
      gcongr
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lap n) (F' := D)
      hs (Eventually.of_forall fun v => by unfold lap; fun_prop) (lap_int hn hw)
      (by unfold D lap; fun_prop) hb (real_lap_int (half_pos hw) (by linarith))
      (Eventually.of_forall fun x v _ => by
        simpa only [D, lap, one_mul, mul_assoc, Pi.neg_apply] using!
          (((hasDerivAt_id' v).mul_const (x : ℂ)).neg.cexp.const_mul ((x : ℂ) ^ (n - 1))))
    exact h.2.differentiableAt.differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w : ℂ => Gamma n * w ^ (-n)) U := by
    intro w hw
    exact (differentiableAt_const _ |>.mul
      (differentiableAt_id.cpow_const (Or.inl hw))).differentiableWithinAt
  refine (hd.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := (↑(1 : ℝ) : ℂ)) (show (0 : ℝ) < 1 from one_pos) ?_ hz
  have ht : Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (↑(1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_injective.ne (ne_of_gt hx)
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := one_pos.trans hx
  dsimp only [lap]
  rw [integral_cpow_mul_exp_neg_mul_Ioi hn hp, one_div,
    inv_cpow_ofReal_nonneg hp.le, cpow_neg, mul_comm]

private def lam (a : ℝ) (n : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then (x : ℂ) ^ (n - 1) / ((Real.exp (a * x) : ℂ) - 1) else 0

private def rate (a y : ℝ) (k : ℕ) : ℂ :=
  ↑(a * ((k : ℝ) + 1)) + ↑(2 * Real.pi * y) * I

private lemma rate_re (a y : ℝ) (k : ℕ) : (rate a y k).re = a * (k + 1) := by
  simp [rate]

private lemma lap_series {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (n : ℂ) (y : ℝ) :
    HasSum (fun k => lap n (rate a y k) x)
      (exp (↑(-2 * Real.pi * x * y) * I) * lam a n x) := by
  let q : ℂ := exp (-(↑(a * x) : ℂ))
  have hq : ‖q‖ < 1 := by simp [q, norm_exp, mul_pos ha hx]
  have he : q * (↑(Real.exp (a * x)) : ℂ) = 1 := by
    dsimp [q]; rw [ofReal_exp, ← exp_add, neg_add_cancel, exp_zero]
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (by
    rintro h; rw [← h, norm_one] at hq; exact lt_irrefl _ hq)
  have he' : (↑(Real.exp (a * x)) : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Real.one_lt_exp_iff.mpr (mul_pos ha hx)).ne')
  have hid : q * (1 - q)⁻¹ = ((↑(Real.exp (a * x)) : ℂ) - 1)⁻¹ := by
    field_simp
    linear_combination he
  convert! ((hasSum_geometric_of_norm_lt_one hq).mul_left q).mul_left
    (exp (↑(-2 * Real.pi * x * y) * I) * (x : ℂ) ^ (n - 1)) using 1
  · ext1 k
    dsimp only [lap, rate, q]
    rw [← exp_nat_mul, ← exp_add, mul_comm (exp _ : ℂ) ((x : ℂ) ^ (n - 1)),
      mul_assoc ((x : ℂ) ^ (n - 1)), ← exp_add]
    push_cast
    congr 2; ring
  · rw [hid, lam, if_pos hx, div_eq_mul_inv, ← mul_assoc]

private lemma pseries {s : ℝ} (hs : 1 < s) :
    Summable fun k : ℕ => 1 / (k + 1 : ℝ) ^ s := by
  refine ((Real.summable_one_div_nat_add_rpow 1 s).mpr hs).congr fun k => ?_
  rw [abs_of_pos (show 0 < (k : ℝ) + 1 by positivity)]

private lemma fourier_lam {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 1 < n.re) (y : ℝ) :
    𝓕 (lam a n) y = ∑' k, Gamma n * rate a y k ^ (-n) := by
  have hp (k : ℕ) : 0 < (rate a y k).re := by rw [rate_re]; positivity
  have hn' := one_pos.trans hn
  have hi (k : ℕ) := lap_int hn' (hp k)
  have hs : Summable fun k => ∫ x in Ioi 0, ‖lap n (rate a y k) x‖ := by
    refine ((pseries hn).mul_left ((1 / a) ^ n.re * Real.Gamma n.re)).congr fun k => ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => norm_lap n (rate a y k) hx),
      Real.integral_rpow_mul_exp_neg_mul_Ioi hn' (hp k), rate_re, one_div, one_div, one_div,
      Real.inv_rpow ha.le, Real.inv_rpow (by positivity),
      Real.mul_rpow ha.le (by positivity), mul_inv]
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc
    _ = ∫ x in Ioi 0, ∑' k, lap n (rate a y k) x := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
      ext1 x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (mem_Ioi.mpr hx), (lap_series ha hx n y).tsum_eq, smul_eq_mul]
      · simp [hx, lam, indicator]
    _ = _ := by
      rw [← integral_tsum_of_summable_integral_norm hi hs]
      exact tsum_congr fun k => lap_eval hn' (hp k)

private lemma norm_lam {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (n : ℂ) :
    ‖lam a n x‖ = x ^ (n.re - 1) / (Real.exp (a * x) - 1) := by
  rw [lam, if_pos hx, norm_div, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ← ofReal_one,
    ← ofReal_sub, norm_real, Real.norm_of_nonneg
      (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hx)).le)]

private lemma lam_bound {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (n : ℂ) :
    ‖lam a n x‖ ≤ x ^ (n.re - 2) / a := by
  rw [norm_lam ha hx]
  calc
    _ ≤ x ^ (n.re - 1) / (a * x) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ha hx)
        (by linarith [Real.add_one_le_exp (a * x)])
    _ = _ := by
      rw [show n.re - 2 = n.re - 1 - 1 by ring, Real.rpow_sub_one hx.ne' (n.re - 1)]
      ring

private lemma lam_cont {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    Continuous (lam a n) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact continuousAt_const.congr (f := fun _ => (0 : ℂ)) (by
      filter_upwards [gt_mem_nhds h] with y hy using (by simp [lam, not_lt.mpr hy.le]))
  · rw [ContinuousAt, show lam a n 0 = 0 by simp [lam]]
    have he : 0 < n.re - 2 := by linarith
    have ht : Continuous (fun y : ℝ => |y| ^ (n.re - 2) / a) :=
      (continuous_abs.rpow_const (fun _ => Or.inr he.le)).div_const _
    refine squeeze_zero_norm (a := fun y : ℝ => |y| ^ (n.re - 2) / a) (fun y => ?_) ?_
    · by_cases hy : 0 < y
      · rw [abs_of_pos hy]; exact lam_bound ha hy n
      · simp only [lam, if_neg hy, norm_zero]; positivity
    · simpa [Real.zero_rpow he.ne'] using ht.tendsto 0
  · have hz : (↑(Real.exp (a * x)) : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Real.one_lt_exp_iff.mpr (mul_pos ha h)).ne')
    have hc : ContinuousAt (fun y : ℝ =>
        (y : ℂ) ^ (n - 1) / ((Real.exp (a * y) : ℂ) - 1)) x :=
      (continuousAt_ofReal_cpow_const x _ (Or.inr h.ne')).div (by fun_prop) hz
    exact hc.congr (by filter_upwards [lt_mem_nhds h] with y hy using (by simp [lam, hy]))

private lemma lam_decay {a : ℝ} (ha : 0 < a) (n : ℂ) :
    lam a n =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  rw [cocompact_eq_atBot_atTop, isBigO_sup, isBigO_iff, isBigO_iff]
  constructor
  · refine ⟨0, ?_⟩
    filter_upwards [eventually_le_atBot 0] with x hx
    simp [lam, not_lt.mpr hx]
  · refine ⟨2, ?_⟩
    filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop (n.re - 1 + 2) ha).bound one_pos,
      eventually_gt_atTop (1 / a)] with x h hx
    have hx' : 0 < x := lt_trans (by positivity) hx
    have he : 2 ≤ Real.exp (a * x) := by
      rw [div_lt_iff₀ ha] at hx
      nlinarith [Real.add_one_le_exp (a * x)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
      Real.rpow_add hx'] at h
    rw [norm_lam ha hx', abs_of_pos hx', Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hx'.le, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith

private def quadrant (a : ℝ) (n : ℂ) (s : ℝ) (m k : ℕ) :=
  Gamma n * rate a (s * (m + 1)) k ^ (-n)

private def coeff (a : ℝ) (n : ℂ) (s : ℝ) (m : ℕ) :=
  ∑' k, quadrant a n s m k

private def sector (a : ℝ) (n : ℂ) (s : ℝ) := ∑' m, coeff a n s m

-- Both quadrants are absolutely summable even with a small power of the frequency.
private lemma quadrant_bound {a s : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re)
    (hs : |s| = 1) (m k : ℕ) :
    ‖quadrant a n s m k‖ ≤
      (‖Gamma n‖ * Real.exp (Real.pi * |n.im|) /
        ((2 * Real.pi) ^ (n.re / 2) * a ^ (n.re / 2))) *
        (1 / (m + 1 : ℝ) ^ (n.re / 2) * (1 / (k + 1 : ℝ) ^ (n.re / 2))) := by
  let z := rate a (s * (m + 1)) k
  have hr : a * (k + 1) ≤ ‖z‖ := (rate_re _ _ _).symm.le.trans (re_le_norm z)
  have hi : 2 * Real.pi * (m + 1) ≤ ‖z‖ := by
    have := abs_im_le_norm z
    simpa [z, rate, abs_mul, hs, abs_of_pos Real.pi_pos,
      abs_of_pos (show 0 < (m : ℝ) + 1 by positivity)] using this
  have hp : 0 < n.re / 2 := by linarith
  have hz : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hr
  have hpow : (2 * Real.pi * (m + 1)) ^ (n.re / 2) * (a * (k + 1)) ^ (n.re / 2) ≤
      ‖z‖ ^ n.re := by
    have hh := mul_le_mul (Real.rpow_le_rpow (by positivity) hi hp.le)
      (Real.rpow_le_rpow (by positivity) hr hp.le) (by positivity) (by positivity)
    rwa [← Real.rpow_add hz, add_halves] at hh
  have harg : z.arg * n.im ≤ Real.pi * |n.im| :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_arg_le_pi _)
  change ‖Gamma n * z ^ (-n)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_cpow_le _ _) (norm_nonneg _)).trans ?_
  rw [neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul, Real.rpow_neg hz.le]
  calc
    _ ≤ ‖Gamma n‖ * (((2 * Real.pi * (m + 1)) ^ (n.re / 2) *
          (a * (k + 1)) ^ (n.re / 2))⁻¹ * Real.exp (Real.pi * |n.im|)) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (show 0 ≤ 2 * Real.pi by positivity) (by positivity),
        Real.mul_rpow ha.le (by positivity)]
      simp only [div_eq_mul_inv, mul_inv]; ring

private lemma quadrant_summable {a s : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re)
    (hs : |s| = 1) : Summable (Function.uncurry (quadrant a n s)) := by
  have h := pseries (s := n.re / 2) (by linarith)
  exact (summable_mul_of_summable_norm h.norm h.norm).mul_left _
    |>.of_norm_bounded (fun p => quadrant_bound ha hn hs p.1 p.2)

private lemma weighted_coeff {a s d : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re)
    (hs : |s| = 1) (hd : 1 < n.re / 2 - d) :
    Summable fun m : ℕ => ‖coeff a n s m‖ * (m + 1 : ℝ) ^ d := by
  let C := ‖Gamma n‖ * Real.exp (Real.pi * |n.im|) /
    ((2 * Real.pi) ^ (n.re / 2) * a ^ (n.re / 2))
  have hw : Summable fun p : ℕ × ℕ =>
      ‖quadrant a n s p.1 p.2‖ * (p.1 + 1 : ℝ) ^ d := by
    refine ((summable_mul_of_summable_norm (pseries hd).norm
      (pseries (s := n.re / 2) (by linarith)).norm).mul_left C).of_nonneg_of_le
      (fun p => by positivity) ?_
    rintro ⟨m, k⟩
    refine (mul_le_mul_of_nonneg_right (quadrant_bound ha hn hs m k) (by positivity)).trans ?_
    dsimp only [C]
    rw [Real.rpow_sub (show 0 < (m : ℝ) + 1 by positivity)]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    exact le_of_eq (by ring)
  refine hw.prod.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  dsimp only
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right
    (norm_tsum_le_tsum_norm ((quadrant_summable ha hn hs).prod_factor m).norm) (by positivity)

private lemma zero_coeff {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    𝓕 (lam a n) 0 = Gamma n * riemannZeta n / (a : ℂ) ^ n := by
  rw [fourier_lam ha (by linarith : 1 < n.re),
    zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith : 1 < n.re),
    ← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun k => ?_
  have hr : rate a 0 k = (a : ℂ) * ↑((k : ℝ) + 1) := by simp [rate]
  rw [hr, cpow_neg, mul_cpow_ofReal_nonneg ha.le (by positivity)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv]; ring

private def wave (m : ℕ) (x : ℝ) : ℂ := exp ((m : ℂ) * (2 * Real.pi * I) * x)

private lemma wave_norm (m : ℕ) (x : ℝ) : ‖wave m x‖ = 1 := by
  simp [wave, norm_exp]

private def band (c : ℕ → ℂ) (x : ℝ) := ∑' m, c m * wave (m + 1) x

private lemma band_sum {c : ℕ → ℂ} (hc : Summable c) (x : ℝ) :
    Summable (fun m => c m * wave (m + 1) x) :=
  hc.norm.of_norm_bounded fun m => by rw [norm_mul, wave_norm, mul_one]

private lemma split_modes {f : ℤ → ℂ} {g h : ℕ → ℂ}
    (hg : Summable g) (hh : Summable h)
    (ep : ∀ m : ℕ, f (m + 1) = g m) (em : ∀ m : ℕ, f (-(m + 1)) = h m) :
    Summable f ∧ ∑' j, f j = f 0 + ∑' m, g m + ∑' m, h m := by
  have hp : Summable (fun m : ℕ => f m) := (summable_nat_add_iff 1).mp
    (hg.congr fun m => by simp only [Nat.cast_add, Nat.cast_one, ep])
  have hm : Summable (fun m : ℕ => f (-(m + 1))) := hh.congr fun m => (em m).symm
  refine ⟨.of_nat_of_neg_add_one hp hm, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hp hm, hp.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, ep, em]

private def periodLam (a : ℝ) (n : ℂ) (x : ℝ) := ∑' j : ℤ, lam a n (x + j)

private lemma period_expansion {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) (x : ℝ) :
    periodLam a n x = Gamma n * riemannZeta n / (a : ℂ) ^ n +
      band (coeff a n 1) x + band (coeff a n (-1)) (-x) := by
  have hp : Summable (coeff a n 1) := (quadrant_summable ha hn (by simp : |(1 : ℝ)| = 1)).prod
  have hm : Summable (coeff a n (-1)) :=
    (quadrant_summable ha hn (by simp : |(-1 : ℝ)| = 1)).prod
  let F := fun j : ℤ => 𝓕 (lam a n) (j : ℝ)
  have ep (m : ℕ) : F (m + 1) = coeff a n 1 m := by
    simp [F, fourier_lam ha (by linarith : 1 < n.re), coeff, quadrant]
  have em (m : ℕ) : F (-(m + 1)) = coeff a n (-1) m := by
    simp [F, fourier_lam ha (by linarith : 1 < n.re), coeff, quadrant]
  rw [periodLam, Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (lam_cont ha hn) one_lt_two (lam_decay ha n) (split_modes hp hm ep em).1,
    (split_modes (f := fun j => F j * fourier j (x : UnitAddCircle))
      (band_sum hp x) (band_sum hm (-x)) (fun m => by
        rw [ep, fourier_coe_apply, wave]; push_cast; ring_nf) (fun m => by
        rw [em, fourier_coe_apply, wave]; push_cast; ring_nf)).2]
  simp [F, zero_coeff ha hn, band]

private lemma lam_shifts {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re)
    (K : TopologicalSpace.Compacts ℝ) :
    Summable fun j : ℤ =>
      ‖((⟨lam a n, lam_cont ha hn⟩ : C(ℝ, ℂ)).comp
        (ContinuousMap.addRight j)).restrict (K : Set ℝ)‖ :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_norm_restrict_cocompact ⟨lam a n, lam_cont ha hn⟩ two_pos (lam_decay ha n) K).comp_tendsto
      Int.tendsto_coe_cofinite)

private lemma lam_sum {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    HasSum (fun k : ℕ => ((k : ℂ) + 1) ^ (n - 1) /
      ((Real.exp (a * ((k : ℝ) + 1)) : ℂ) - 1))
      (Gamma n * riemannZeta n / (a : ℂ) ^ n + sector a n 1 + sector a n (-1)) := by
  have hs : Summable (fun j : ℤ => lam a n (0 + j)) :=
    (lam_shifts ha hn ⟨Icc 0 1, isCompact_Icc⟩).of_norm_bounded fun j =>
      ContinuousMap.norm_coe_le_norm
        (((⟨lam a n, lam_cont ha hn⟩ : C(ℝ, ℂ)).comp
          (ContinuousMap.addRight j)).restrict (Icc 0 1)) ⟨0, le_rfl, zero_le_one⟩
  have he : periodLam a n 0 =
      Gamma n * riemannZeta n / (a : ℂ) ^ n + sector a n 1 + sector a n (-1) := by
    simp [period_expansion ha hn, sector, band, wave]
  rw [← he]
  have ht : HasSum (fun k : ℕ => lam a n k) (periodLam a n 0) := by
    convert! hs.hasSum.nat_add_neg_add_one using 1
    ext1 k
    have h : ¬(0 < -((k : ℝ) + 1)) := not_lt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    simp only [zero_add, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, lam,
      if_neg h, add_zero]
  have h := (hasSum_nat_add_iff' 1).mpr ht
  simpa [lam, show ∀ k : ℕ, 0 < (k : ℝ) + 1 from fun k => by positivity] using h

private def cell := Ioc (-(1/2 : ℝ)) (1/2)

private lemma cell_abs {x : ℝ} (hx : x ∈ cell) : |x| ≤ 1/2 :=
  abs_le.mpr ⟨hx.1.le, hx.2⟩

private lemma cell_interval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : (∫ x in cell, g x) = ∫ x in -(1/2 : ℝ)..1/2, g x :=
  (intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2)).symm

private lemma cell_reflect (g : ℝ → ℂ) :
    (∫ x in cell, g (-x)) = ∫ x in cell, g x := by
  rw [cell_interval, cell_interval, intervalIntegral.integral_comp_neg, neg_neg]

private def ker (x : ℝ) : ℂ :=
  ↑(Real.cos (Real.pi * x) / Real.sin (Real.pi * x))

private lemma ker_odd (x : ℝ) : ker (-x) = -ker x := by
  simp [ker, div_neg]

private lemma ker_bound {x : ℝ} (hx : x ∈ cell) (h : x ≠ 0) : ‖ker x‖ ≤ 1 / |x| := by
  have hp := Real.pi_pos
  have hl : |x| ≤ |Real.sin (Real.pi * x)| := by
    have hh : |Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hp]; nlinarith [cell_abs hx]
    refine le_trans ?_ (Real.mul_abs_le_abs_sin hh)
    rw [abs_mul, abs_of_pos hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith [abs_nonneg x]
  rw [ker, norm_real, Real.norm_eq_abs, abs_div]
  exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (abs_pos.mpr h) hl

private lemma wave_int (m : ℕ) : IntegrableOn (wave m) cell := by
  have h : Continuous (wave m) := by unfold wave; fun_prop
  exact h.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma wave_eval (m : ℕ) : (∫ x in cell, wave (m+1) x) = 0 := by
  rw [cell_interval]
  unfold wave
  let z : ℂ := ↑(m + 1) * (2 * Real.pi * I)
  have hz : z ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      (mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') I_ne_zero)
  rw [integral_exp_mul_complex hz, (exp_eq_exp_iff_exp_sub_eq_one.mpr (show
    exp (z * ↑((1:ℝ)/2) - z * ↑(-(1/2:ℝ))) = 1 from by
      rw [← mul_sub, ← ofReal_sub, show (1:ℝ)/2 - -(1/2) = 1 by norm_num, ofReal_one, mul_one]
      exact exp_nat_mul_two_pi_mul_I (m+1))), sub_self, zero_div]

private def mode (m : ℕ) (x : ℝ) := (wave m x - 1) * ker x

private lemma mode_step (m : ℕ) {x : ℝ} (hx : x ∈ cell) (h : x ≠ 0) :
    mode (m+1) x = mode m x + I * (wave (m+1) x + wave m x) := by
  have he : wave 1 x ≠ 1 := by
    simp only [wave, Nat.cast_one, one_mul, ne_eq, exp_eq_one_iff]
    rintro ⟨j, hj⟩
    have hp : 2 * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') I_ne_zero
    rw [mul_comm _ (x : ℂ)] at hj
    have heq : x = (j : ℝ) := by exact_mod_cast mul_right_cancel₀ hp hj
    have ha := cell_abs hx
    have hj' : j ≠ 0 := by rintro rfl; simp [heq] at h
    rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ hj' with hj' | hj' <;>
      linarith [le_abs_self x, neg_le_abs x]
  have hw : wave (m+1) x = wave m x * wave 1 x := by
    simp only [wave, ← exp_add, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hk : ker x = (wave 1 x + 1) / (I * (1 - wave 1 x)) := by
    simp only [ker, ofReal_div, ofReal_cos, ofReal_sin, ofReal_mul, wave, Nat.cast_one, one_mul]
    exact cot_pi_eq_exp_ratio x
  have hc : (wave 1 x - 1) * ker x = I * (wave 1 x + 1) := by
    rw [hk, ← neg_sub (1 : ℂ), mul_div_assoc', div_eq_iff
      (mul_ne_zero I_ne_zero (sub_ne_zero.mpr he.symm))]
    linear_combination -(1 - wave 1 x) * (wave 1 x + 1) * I_sq
  unfold mode
  rw [hw]
  linear_combination wave m x * hc

-- The regularized Hilbert kernel acts by i on each strictly positive frequency.
private lemma mode_eval (m : ℕ) : IntegrableOn (mode m) cell ∧
    (∫ x in cell, mode m x) = if m = 0 then 0 else I := by
  induction m with
  | zero =>
    have h0 : mode 0 = fun _ => 0 := by ext1; simp [mode, wave]
    simp [h0, IntegrableOn]
  | succ m ih =>
    have he : mode (m+1) =ᵐ[volume.restrict cell]
        fun x => mode m x + I * (wave (m+1) x + wave m x) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Ioc),
        ae_restrict_of_ae (volume.ae_ne 0)] with x hx h using mode_step m hx h
    have hi : IntegrableOn (fun x => wave (m+1) x + wave m x) cell :=
      (wave_int (m+1)).add (wave_int m)
    refine ⟨(ih.1.add (hi.const_mul I)).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_add ih.1 (hi.const_mul I), integral_const_mul,
      integral_add (wave_int (m+1)) (wave_int m), ih.2, wave_eval]
    cases m with
    | zero =>
      have h0 : (∫ x in cell, wave 0 x) = 1 := by
        rw [cell_interval]; norm_num [wave, intervalIntegral.integral_const, real_smul]
      simp [h0]
    | succ m => simp [wave_eval]

private lemma mode_bound {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (m : ℕ) {x : ℝ} (hx : x ∈ cell) (h : x ≠ 0) :
    ‖mode (m+1) x‖ ≤ (2 * Real.pi * (m + 1 : ℝ) ^ d) * |x| ^ (d - 1) := by
  have hp := abs_pos.mpr h
  have hl : ‖wave (m+1) x - 1‖ ≤ 2 * Real.pi * (((m : ℝ) + 1) * |x|) ^ d := by
    rcases le_total (((m : ℝ) + 1) * |x|) 1 with hu | hu
    · have he : wave (m+1) x = exp (I * ↑(2 * Real.pi * (((m : ℝ) + 1) * x))) := by
        unfold wave; push_cast; ring_nf
      rw [he]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul,
        abs_of_pos (by positivity : 0 < (m : ℝ) + 1)]
      exact mul_le_mul_of_nonneg_left
        (by simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) hu hd')
        (by positivity)
    · refine (norm_sub_le _ _).trans ?_
      rw [wave_norm, norm_one]
      nlinarith [Real.one_le_rpow hu hd.le, Real.pi_gt_three]
  rw [mode, norm_mul]
  refine (mul_le_mul hl (ker_bound hx h) (norm_nonneg _) (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) hp.le, Real.rpow_sub_one hp.ne']
  exact le_of_eq (by ring)

private lemma weight_int {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun x : ℝ => |x| ^ (d-1)) cell := by
  rw [cell, integrableOn_Ioc_iff_integrableOn_Ioo, ← zero_add ((1:ℝ)/2),
    show -(0 + (1:ℝ)/2) = 0 - 1/2 by ring, ← Real.ball_eq_Ioo]
  refine integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := 1-d)
    (by simp; linarith) (Eventually.of_forall fun x => ?_)
    (Measurable.aestronglyMeasurable (by fun_prop))
  simp [Real.norm_eq_abs, Real.abs_rpow_of_nonneg (abs_nonneg x)]

private def regular (c : ℕ → ℂ) (x : ℝ) := (band c x - ∑' m, c m) * ker x

private lemma regular_eval {c : ℕ → ℂ} {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hc : Summable c) (hw : Summable fun m : ℕ => ‖c m‖ * (m + 1 : ℝ) ^ d) :
    IntegrableOn (regular c) cell ∧ (∫ x in cell, regular c x) = (∑' m, c m) * I := by
  let b := fun m : ℕ => 2 * Real.pi * (‖c m‖ * (m + 1 : ℝ) ^ d)
  have hb : Summable b := hw.mul_left _
  let bound := fun m : ℕ => fun x : ℝ => b m * |x| ^ (d-1)
  let F := fun m : ℕ => fun x : ℝ => c m * mode (m+1) x
  have hs (x : ℝ) : HasSum (fun m => F m x) (regular c x) := by
    convert! (((band_sum hc x).hasSum.sub hc.hasSum).mul_right (ker x)) using 1
    ext1 m
    dsimp [mode, F]; ring
  have hbound : ∀ᵐ x ∂volume.restrict cell, ∀ m, ‖F m x‖ ≤ bound m x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Ioc),
      ae_restrict_of_ae (volume.ae_ne 0)] with x hx h m
    rw [show F m x = c m * mode (m+1) x from rfl, norm_mul]
    refine (mul_le_mul_of_nonneg_left (mode_bound hd hd' m hx h) (norm_nonneg _)).trans ?_
    dsimp only [bound, b]
    exact le_of_eq (by ring)
  have hb' (x : ℝ) : Summable fun m => bound m x := hb.mul_right _
  have hi : Integrable (fun x => ∑' m, bound m x) (volume.restrict cell) := by
    simp only [bound, tsum_mul_right]
    exact (weight_int hd).const_mul _
  have hm (m : ℕ) : AEStronglyMeasurable (F m) (volume.restrict cell) :=
    ((mode_eval (m+1)).1.const_mul _).aestronglyMeasurable
  constructor
  · refine hi.mono' ?_ (hbound.mono fun x hx => (hs x).norm_le_of_bounded (hb' x).hasSum hx)
    exact (AEStronglyMeasurable.tsum hm).congr
      (Eventually.of_forall fun x => (hs x).tsum_eq)
  · have ht := hasSum_integral_of_dominated_convergence bound hm
      (fun m => hbound.mono fun _ hx => hx m) (Eventually.of_forall hb') hi
      (Eventually.of_forall hs)
    rw [← ht.tsum_eq, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    simp only [F, integral_const_mul, (mode_eval (m+1)).2, Nat.succ_ne_zero, if_false]

private lemma reflect_int {g : ℝ → ℂ} (hg : IntegrableOn g cell) :
    IntegrableOn (fun x => g (-x)) cell := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : -(1/2:ℝ) ≤ 1/2)).mpr hg
  have hh := ((IntervalIntegrable.iff_comp_neg (by simp)).mp h).symm
  rw [neg_neg] at hh
  exact hh.1

private def regLam (a : ℝ) (n : ℂ) (x : ℝ) :=
  (periodLam a n x - periodLam a n 0) * ker x

private lemma regLam_eval {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    IntegrableOn (regLam a n) cell ∧
      (∫ x in cell, regLam a n x) = (sector a n 1 - sector a n (-1)) * I := by
  let d := min 1 ((n.re - 2)/4)
  have hd : 0 < d := lt_min one_pos (by linarith)
  have hd' : 1 < n.re / 2 - d := by
    have : d ≤ (n.re - 2)/4 := min_le_right _ _
    linarith
  have eval (s : ℝ) (hs : |s| = 1) :=
    regular_eval hd (min_le_left _ _) (c := coeff a n s) (quadrant_summable ha hn hs).prod
      (weighted_coeff ha hn hs hd')
  have hp := eval 1 (by simp)
  have hm := eval (-1) (by simp)
  have he : regLam a n = fun x => regular (coeff a n 1) x - regular (coeff a n (-1)) (-x) := by
    ext1 x
    have hb (c : ℕ → ℂ) : band c 0 = ∑' m, c m := by simp [band, wave]
    simp only [regLam, regular, period_expansion ha hn, neg_zero, hb, ker_odd]
    ring
  rw [he]
  refine ⟨hp.1.sub (reflect_int hm.1), ?_⟩
  rw [integral_sub hp.1 (reflect_int hm.1), cell_reflect, hp.2, hm.2, sub_mul]
  rfl

private def window (e : ℝ) := {x : ℝ | e ≤ |x|}

private def avoid (e : ℝ) := {x : ℝ | ∀ j : ℤ, e ≤ |x - j|}

private def cut (e : ℝ) := (avoid e).indicator ker

private lemma meas_window (e : ℝ) : MeasurableSet (window e) :=
  measurableSet_le measurable_const measurable_id.abs

private lemma meas_avoid (e : ℝ) : MeasurableSet (avoid e) := by
  rw [avoid, ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (by fun_prop)

private lemma cut_on_cell {x : ℝ} (hx : x ∈ cell) (j : ℤ) (e : ℝ) :
    cut e (x + j) = (window e).indicator ker x := by
  have he : x + j ∈ avoid e ↔ x ∈ window e := by
    change (∀ k : ℤ, e ≤ |x + j - k|) ↔ e ≤ |x|
    refine ⟨fun h => by simpa using h j, fun h k => ?_⟩
    by_cases hj : j = k
    · simpa [hj] using h
    have ht : 1 ≤ |(j : ℝ) - k| := by
      have : 1 ≤ |j - k| := not_lt.mp (by rwa [Int.abs_lt_one_iff, sub_eq_zero])
      exact_mod_cast this
    have ht' : |(j : ℝ) - k| ≤ |x + j - k| + |x| := by
      simpa only [show x + j - k - x = (j : ℝ) - k by ring] using abs_sub (x + j - k) x
    linarith [cell_abs hx]
  have hk : ker (x + j) = ker x := by
    rw [ker, ker, mul_add, mul_comm Real.pi (j : ℝ), Real.cos_add_int_mul_pi,
      Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero j (by norm_num))]
  by_cases h : x ∈ window e
  · rw [cut, indicator_of_mem (he.mpr h), indicator_of_mem h, hk]
  · rw [cut, indicator_of_notMem (mt he.mp h), indicator_of_notMem h]

private lemma cut_bound {e : ℝ} (he : 0 < e) (x : ℝ) : ‖cut e x‖ ≤ 1 / e := by
  have hu : x ∈ ⋃ j : ℤ, Ioc (-(1/2 : ℝ) + j) (-(1/2 : ℝ) + j + 1) := by
    rw [iUnion_Ioc_add_intCast]; exact mem_univ _
  obtain ⟨j, hj, hj'⟩ := mem_iUnion.mp hu
  have hx : x - j ∈ cell := ⟨by linarith, by linarith⟩
  have h := cut_on_cell hx j e
  rw [sub_add_cancel] at h
  rw [h]
  by_cases hm : x - j ∈ window e
  · change e ≤ |x - j| at hm
    rw [indicator_of_mem (show x - j ∈ window e from hm)]
    exact (ker_bound hx (abs_pos.mp (he.trans_le hm))).trans (one_div_le_one_div_of_le he hm)
  · rw [indicator_of_notMem hm, norm_zero]; positivity

private lemma shifted_cell_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Integrable g) :
    HasSum (fun j : ℤ => ∫ x in cell, g (x + j)) (∫ x, g x) := by
  convert! hg.hasSum_intervalIntegral (-(1/2 : ℝ)) using 1
  ext1 j
  rw [cell_interval, intervalIntegral.integral_comp_add_right,
    show -(1/2 : ℝ) + j + 1 = 1/2 + j by ring]

private lemma unfold_cell {g : ℝ → ℂ} (hg : Integrable g) :
    (∫ x, g x) = ∫ x in cell, ∑' j : ℤ, g (x + j) := by
  rw [← (shifted_cell_sum hg).tsum_eq]
  exact integral_tsum_of_summable_integral_norm
    (F := fun j : ℤ => fun x => g (x + j))
    (fun j => (hg.comp_add_right j).integrableOn) (shifted_cell_sum hg.norm).summable

private lemma lam_cut_int {a e : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) (he : 0 < e) :
    Integrable (fun x => lam a n x * cut e x) := by
  have hi : Integrable (lam a n) := Real.integrable_of_summable_norm_Icc
    (f := ⟨_, lam_cont ha hn⟩) (lam_shifts ha hn ⟨Icc 0 1, isCompact_Icc⟩)
  exact hi.mul_bdd ((show Measurable ker by unfold ker; fun_prop).indicator
    (meas_avoid e)).aestronglyMeasurable (Eventually.of_forall (cut_bound he))

private lemma window_zero {e : ℝ} (he : 0 < e) :
    IntegrableOn ((window e).indicator ker) cell ∧
      (∫ x in cell, (window e).indicator ker x) = 0 := by
  let g := (window e).indicator ker
  have hg : IntegrableOn g cell := by
    have hi : IntegrableOn (fun _ : ℝ => 1 / e) cell := integrableOn_const
      (show volume (Ioc (-(1/2:ℝ)) (1/2)) ≠ ⊤ by rw [Real.volume_Ioc]; finiteness)
    refine hi.mono' (((show Measurable ker by unfold ker; fun_prop).indicator
      (meas_window e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Ioc)] with x hx
    dsimp only [g]
    rw [← cut_on_cell hx 0 e]
    exact cut_bound he _
  have hodd : (fun x => g (-x)) = fun x => -g x := by
    ext1 x
    simp only [g, indicator, window, mem_ofPred_eq, abs_neg, ker_odd]
    split <;> simp
  have H := cell_reflect g
  rw [hodd, integral_neg] at H
  exact ⟨hg, neg_eq_self.mp H⟩

private lemma cutoff_eval {a e : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) (he : 0 < e) :
    (∫ x, lam a n x * cut e x) = ∫ x in cell, (window e).indicator (regLam a n) x := by
  rw [unfold_cell (lam_cut_int ha hn he)]
  have hw := window_zero he
  calc
    _ = ∫ x in cell, (window e).indicator (regLam a n) x +
          periodLam a n 0 * (window e).indicator ker x := by
      refine setIntegral_congr_fun (show MeasurableSet cell from measurableSet_Ioc) fun x hx => ?_
      simp only [cut_on_cell hx, tsum_mul_right, periodLam]
      by_cases hh : x ∈ window e
      · simp only [indicator_of_mem hh, regLam, periodLam]; ring
      · simp [hh]
    _ = _ := by
      rw [integral_add ((regLam_eval ha hn).1.indicator (meas_window e))
        (hw.1.const_mul _), integral_const_mul, hw.2, mul_zero, add_zero]

private lemma cutoff_limit {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    Tendsto (fun e => ∫ x, lam a n x * cut e x) (𝓝[>] 0)
      (𝓝 ((sector a n 1 - sector a n (-1)) * I)) := by
  have hg := regLam_eval ha hn
  rw [← hg.2]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun e => (window e).indicator (regLam a n)) (fun x => ‖regLam a n x‖)
    (Eventually.of_forall fun e => (hg.1.indicator (meas_window e)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    hg.1.norm ?_).congr' ?_
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr hx))] with e he
    exact (indicator_of_mem (show x ∈ window e from le_of_lt he) _).symm
  · filter_upwards [self_mem_nhdsWithin] with e he using (cutoff_eval ha hn he).symm

-- Unlike the other integers, zero is not punctured in the stated integral.
private def punct (r e : ℝ) := {x : ℝ | 0 < x ∧ ∀ k : ℕ, e ≤ |x - r * (k + 1)|}

private lemma meas_punct (r e : ℝ) : MeasurableSet (punct r e) := by
  refine measurableSet_Ioi.inter ?_
  change MeasurableSet {x : ℝ | ∀ k : ℕ, e ≤ |x - r * (k + 1)|}
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)

private lemma punct_split {a e : ℝ} {n : ℂ} (he : e < 1/2) (x : ℝ) :
    (punct 1 e).indicator (fun t => lam a n t * ker t) x =
      lam a n x * cut e x + (Ioo 0 e).indicator (fun t => lam a n t * ker t) x := by
  by_cases hx : 0 < x
  · by_cases h : x < e
    · have hp : x ∈ punct 1 e := by
        refine ⟨hx, fun k => ?_⟩
        rw [one_mul]
        linarith [neg_le_abs (x - ((k:ℝ)+1)), Nat.cast_nonneg (α := ℝ) k]
      have hn : x ∉ avoid e := fun H => (not_le.mpr h) (by simpa [abs_of_pos hx] using H 0)
      rw [indicator_of_mem hp, cut, indicator_of_notMem hn,
        indicator_of_mem (show x ∈ Ioo 0 e from ⟨hx, h⟩), mul_zero, zero_add]
    · have hi : x ∉ Ioo 0 e := fun H => h H.2
      have heq : x ∈ punct 1 e ↔ x ∈ avoid e := by
        constructor
        · intro hp j
          rcases le_or_gt j 0 with hj | hj
          · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
            linarith [le_abs_self (x - (j:ℝ))]
          · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) + 1 := ⟨(j-1).toNat, by omega⟩
            simpa using hp.2 k
        · exact fun H => ⟨hx, fun k => by simpa using H ((k:ℤ)+1)⟩
      rw [indicator_of_notMem hi, add_zero, cut, ← indicator_mul_right]
      by_cases hp : x ∈ punct 1 e
      · rw [indicator_of_mem hp, indicator_of_mem (heq.mp hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (mt heq.mpr hp)]
  · simp [indicator, punct, lam, hx]

private lemma origin_int {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    IntegrableOn (fun x => lam a n x * ker x) cell := by
  have hi := weight_int (d := n.re - 2) (by linarith)
  refine (hi.div_const a).mono' ((lam_cont ha hn).aestronglyMeasurable.mul
    (show Measurable ker by unfold ker; fun_prop).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet cell from measurableSet_Ioc)] with x hx
  by_cases hp : 0 < x
  · rw [norm_mul]
    refine (mul_le_mul (lam_bound ha hp n) (ker_bound hx hp.ne') (norm_nonneg _)
      (by positivity)).trans ?_
    rw [abs_of_pos hp, Real.rpow_sub_one hp.ne' (n.re - 2)]
    exact le_of_eq (by ring)
  · simp only [lam, if_neg hp, zero_mul, norm_zero]; positivity

private lemma pv_unit {a : ℝ} {n : ℂ} (ha : 0 < a) (hn : 2 < n.re) :
    Tendsto (fun e => ∫ x in punct 1 e, lam a n x * ker x) (𝓝[>] 0)
      (𝓝 ((sector a n 1 - sector a n (-1)) * I)) := by
  let g := fun x => lam a n x * ker x
  have hm : MeasurableSet cell := measurableSet_Ioc
  have hi : Integrable (cell.indicator g) := (origin_int ha hn).integrable_indicator hm
  have ht : Tendsto (volume ∘ (fun e : ℝ => Ioo 0 e)) (𝓝[>] 0) (𝓝 0) := by
    simp only [Function.comp_def, Real.volume_Ioo, sub_zero]
    simpa using ENNReal.tendsto_ofReal
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))
  have h := (cutoff_limit ha hn).add (hi.tendsto_setIntegral_nhds_zero ht)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with e he he'
  have hsub : Ioo 0 e ⊆ cell := fun x hx =>
    ⟨by linarith [hx.1], hx.2.le.trans (le_of_lt he')⟩
  rw [setIntegral_congr_fun measurableSet_Ioo
    (show EqOn (cell.indicator g) g (Ioo 0 e) from fun x hx => indicator_of_mem (hsub hx) _),
    ← integral_indicator (meas_punct 1 e), ← integral_indicator measurableSet_Ioo,
    ← integral_add (lam_cut_int ha hn he)
      (((origin_int ha hn).mono_set hsub).integrable_indicator measurableSet_Ioo)]
  exact integral_congr_ae (Eventually.of_forall fun x => (punct_split he' x).symm)

private lemma scale_punct {r : ℝ} (hr : 0 < r) (x e : ℝ) :
    r * x ∈ punct r e ↔ x ∈ punct 1 (e/r) := by
  simp only [punct, mem_ofPred_eq, mul_pos_iff_of_pos_left hr, one_mul, ← mul_sub,
    abs_mul, abs_of_pos hr, div_le_iff₀ hr]
  simp only [mul_comm r]

private def pvFun (b : ℝ) (n : ℂ) (x : ℝ) :=
  (x : ℂ) ^ (n - 1) / ((Real.exp (2 * Real.pi * x) : ℂ) - 1) *
    (↑(Real.cos (b * x / 2) / Real.sin (b * x / 2)) : ℂ)

private lemma pv_scale {a b r : ℝ} (hr : 0 < r) (har : 2 * Real.pi * r = a)
    (hbr : b * r = 2 * Real.pi) (n : ℂ) (e : ℝ) :
    (∫ x in punct r e, pvFun b n x) =
      (r : ℂ) ^ n * ∫ x in punct 1 (e/r), lam a n x * ker x := by
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  let F := (punct r e).indicator (pvFun b n)
  have hpt (x : ℝ) : F (r*x) = (r : ℂ) ^ (n-1) *
      (punct 1 (e/r)).indicator (fun t => lam a n t * ker t) x := by
    unfold F
    by_cases hx : x ∈ punct 1 (e/r)
    · rw [indicator_of_mem ((scale_punct hr x e).mpr hx), indicator_of_mem hx,
        pvFun, ofReal_mul, mul_cpow_ofReal_nonneg hr.le hx.1.le, lam, if_pos hx.1, ker,
        ← mul_assoc b, hbr, show 2 * Real.pi * x / 2 = Real.pi * x by ring,
        ← mul_assoc (2 * Real.pi) r, har]
      ring
    · rw [indicator_of_notMem (mt (scale_punct hr x e).mp hx), indicator_of_notMem hx, mul_zero]
  rw [← integral_indicator (meas_punct r e), ← integral_indicator (meas_punct 1 (e/r))]
  calc
    (∫ x, F x) = (r : ℂ) * ∫ x, F (r*x) := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hr), real_smul,
        ofReal_inv, mul_inv_cancel_left₀ hrc]
    _ = _ := by
      simp only [hpt, integral_const_mul, cpow_sub _ _ hrc, cpow_one]
      field_simp

private lemma pv_formula {a b r : ℝ} {n : ℂ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (har : 2 * Real.pi * r = a) (hbr : b * r = 2 * Real.pi) (hn : 2 < n.re) :
    Tendsto (fun e : ℝ => ∫ x in {x : ℝ | 0 < x ∧
        ∀ k : ℕ, e ≤ |x - 2 * Real.pi * ((k : ℝ) + 1) / b|}, pvFun b n x)
      (𝓝[>] 0) (𝓝 ((r : ℂ) ^ n * ((sector a n 1 - sector a n (-1)) * I))) := by
  have ht : Tendsto (fun e : ℝ => e/r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (x := 𝓝 (0:ℝ))) (s := Ioi 0)).div_const r
    · filter_upwards [self_mem_nhdsWithin] with e he using div_pos he hr
  refine (((pv_unit ha hn).comp ht).const_mul ((r : ℂ) ^ n)).congr' (Eventually.of_forall fun e => ?_)
  have he (k : ℕ) : 2 * Real.pi * ((k : ℝ) + 1) / b = r * (k + 1) := by
    rw [← hbr, div_eq_iff hb.ne']; ring
  simp only [Function.comp_apply, he]
  exact (pv_scale hr har hbr n e).symm

-- Rotation and dilation of the two open quadrants. The argument bounds exclude
-- a branch crossing, even when the exponent has nonzero imaginary part.
private lemma rotate_power {z : ℂ} (hz : 0 < z.re) {s r : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : 0 < r) (n : ℂ) :
    ((↑r⁻¹ : ℂ) * (↑s * I * z)) ^ (-n) =
      (r : ℂ) ^ n * exp (-(↑s * (Real.pi * n / 2)) * I) * z ^ (-n) := by
  have h0 := Complex.ne_zero_of_re_pos hz
  have hi : (s : ℂ) * I ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have harg : ((s : ℂ) * I).arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
    have hb := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr
      (show 0 ≤ ((s : ℂ) * I).re by simp))
    constructor <;> linarith
  have hl : log (↑s * I) = ↑s * ((Real.pi : ℂ) / 2) * I := by
    rcases hs with rfl | rfl <;> simp [log_I, log_neg_I]
  have hri : (↑r⁻¹ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hr).ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hri (mul_ne_zero hi h0)),
    log_ofReal_mul (inv_pos.mpr hr) (mul_ne_zero hi h0),
    Real.log_inv, ofReal_neg, ofReal_log hr.le, log_mul hi h0 harg, hl,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), cpow_def_of_ne_zero h0,
    ← exp_add, ← exp_add]
  congr 1
  ring

private lemma rotate_rate {a b r s : ℝ} (hr : 0 < r) (har : 2 * Real.pi * r = a)
    (hbr : b * r = 2 * Real.pi) (hs : s = 1 ∨ s = -1) (m k : ℕ) :
    rate b (s * (m + 1)) k =
      (↑r⁻¹ : ℂ) * (↑s * I * rate a (-s * (k + 1)) m) := by
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  apply mul_left_cancel₀ hrc
  rw [ofReal_inv, mul_inv_cancel_left₀ hrc]
  have hb : (b : ℂ) * r = 2 * Real.pi := by exact_mod_cast hbr
  rw [← har]
  unfold rate
  rcases hs with rfl | rfl <;> push_cast
  all_goals linear_combination (k + 1 : ℂ) * hb + (2 * Real.pi * (k + 1) : ℂ) * I_sq

private lemma sector_swap {a b r : ℝ} {n : ℂ} (ha : 0 < a) (hr : 0 < r)
    (har : 2 * Real.pi * r = a) (hbr : b * r = 2 * Real.pi) (hn : 2 < n.re)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    sector b n s =
      ((r : ℂ) ^ n * exp (-(↑s * (Real.pi * n / 2)) * I)) * sector a n (-s) := by
  have hs' : |-s| = 1 := by rcases hs with rfl | rfl <;> simp
  unfold sector coeff
  rw [← (quadrant_summable ha hn hs').tsum_comm, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hz : 0 < (rate a (-s * (k + 1)) m).re := by rw [rate_re]; positivity
  rw [quadrant, quadrant, rotate_rate hr har hbr hs, rotate_power hz hs hr]
  ring

private lemma scale_constant {b r a : ℝ} (hb : 0 < b) (hr : 0 < r) (h : b * r = a)
    (n : ℂ) : Gamma n * riemannZeta n / (b : ℂ) ^ n =
      (r : ℂ) ^ n * (Gamma n * riemannZeta n / (a : ℂ) ^ n) := by
  have hnr : (r : ℂ) ^ n ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hr.ne'))
  rw [← h, ofReal_mul, mul_cpow_ofReal_nonneg hb.le hr.le, ← div_div, mul_div_cancel₀ _ hnr]

private lemma scale_prefactor {a b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (har : 2 * Real.pi * r = a) (hbr : b * r = 2 * Real.pi) (n : ℂ) :
    (a : ℂ) ^ (n/2) = (b : ℂ) ^ (n/2) * (r : ℂ) ^ n := by
  rw [← har, ← hbr, ofReal_mul, mul_cpow_ofReal_nonneg (mul_pos hb hr).le hr.le,
    ofReal_mul, mul_cpow_ofReal_nonneg hb.le hr.le, mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.mpr hr.ne'), add_halves]

end

theorem solution(α β : ℝ) (n : ℂ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = 4 * Real.pi ^ 2) (hn : 2 < n.re) :
    ∃ S T P : ℂ,
      HasSum (fun k : ℕ => ((k : ℂ) + 1) ^ (n - 1)
        / ((Real.exp (α * ((k : ℝ) + 1)) : ℂ) - 1)) S ∧
      HasSum (fun k : ℕ => ((k : ℂ) + 1) ^ (n - 1)
        / ((Real.exp (β * ((k : ℝ) + 1)) : ℂ) - 1)) T ∧
      Filter.Tendsto
        (fun ε : ℝ => ∫ x in {x : ℝ | 0 < x ∧
            ∀ k : ℕ, ε ≤ |x - 2 * Real.pi * ((k : ℝ) + 1) / β|},
          (x : ℂ) ^ (n - 1) / ((Real.exp (2 * Real.pi * x) : ℂ) - 1)
            * ((Real.cos (β * x / 2) / Real.sin (β * x / 2) : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds P) ∧
      (α : ℂ) ^ (n / 2)
          * (Complex.Gamma n * riemannZeta n / ((2 * Real.pi : ℝ) : ℂ) ^ n
              + Complex.cos ((Real.pi : ℂ) * n / 2) * S)
        = (β : ℂ) ^ (n / 2)
          * (Complex.cos ((Real.pi : ℂ) * n / 2) * Complex.Gamma n * riemannZeta n
                / ((2 * Real.pi : ℝ) : ℂ) ^ n
              + T - Complex.sin ((Real.pi : ℂ) * n / 2) * P) := by
  let r := 2 * Real.pi / β
  have hr : 0 < r := by unfold r; positivity
  have hbr : β * r = 2 * Real.pi := mul_div_cancel₀ _ hβ.ne'
  have har : 2 * Real.pi * r = α := by
    apply mul_right_cancel₀ hβ.ne'
    rw [mul_assoc, mul_comm r, hbr, hαβ]
    ring
  refine ⟨_, _, _, lam_sum hα hn, lam_sum hβ hn, pv_formula hα hβ hr har hbr hn, ?_⟩
  rw [scale_prefactor hβ hr har hbr, sector_swap hα hr har hbr hn (Or.inl rfl),
    sector_swap hα hr har hbr hn (Or.inr rfl)]
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg]
  rw [← neg_mul _ Complex.I, ← Complex.cos_sub_sin_I, ← Complex.cos_add_sin_I,
    scale_constant hβ hr hbr]
  have hz := scale_constant (mul_pos two_pos Real.pi_pos) hr har n
  linear_combination - (β : ℂ) ^ (n/2) * Complex.cos ((Real.pi : ℂ) * n / 2) * hz
