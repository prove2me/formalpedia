-- Prove2me | solution 1 for BoundedPrimeGap.zhangLemma2_O3_perron_inversion_v3c
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T13:53:16.131672+00:00
-- url     : https://prove2.me/submissions/97b96b68-8c4d-475a-bbc2-5835d0662607

import Mathlib
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
import Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3

open Filter Topology Set MeasureTheory Complex Real Asymptotics
open scoped Interval BigOperators

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

open BoundedPrimeGap

/-- The high-order Perron kernel g_m(t) = (-log t)^m / m! on (0,1], 0 elsewhere. -/
noncomputable def zhKernel (m : ℕ) (t : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator
    (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) t

lemma zhKernel_zero_eq :
    zhKernel 0 = (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
  funext t
  simp [zhKernel]

/-- Local integrability on (0,∞). -/
lemma zhKernel_locallyIntegrable (m : ℕ) : LocallyIntegrableOn (zhKernel m) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hKcompact
  have hcont : ContinuousOn (fun t : ℝ => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) K := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hK ht)
    fun_prop (disch := aesop)
  rw [show zhKernel m = (Set.Ioc (0 : ℝ) 1).indicator
        (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) by rfl]
  rw [integrableOn_indicator_iff measurableSet_Ioc]
  have hEq : Ioc (0 : ℝ) 1 ∩ K = Icc (0 : ℝ) 1 ∩ K := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2⟩
    · intro hx
      exact ⟨⟨lt_of_le_of_ne' hx.1.1 (ne_of_gt (hK hx.2)), hx.1.2⟩, hx.2⟩
  rw [hEq]
  exact (hcont.mono (inter_subset_right)).integrableOn_compact
    (hKcompact.inter_left isClosed_Icc)

/-- At infinity the kernel is eventually zero (supported in (0,1]). -/
lemma zhKernel_isBigO_top (m : ℕ) {a : ℝ} :
    zhKernel m =O[atTop] (fun t : ℝ => t ^ (-a)) := by
  refine (isBigO_zero (fun t : ℝ => t ^ (-a)) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp [zhKernel, show ¬ t ∈ Ioc (0 : ℝ) 1 from by intro h; exact (not_le_of_gt ht) h.2]

/-- At 0+ the kernel is O(t^{-b}) for b>0, from |log t|^m = o(t^{-b}). -/
lemma zhKernel_isBigO_zero (m : ℕ) {b : ℝ} (hb : 0 < b) :
    zhKernel m =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  have hlittle : (fun t : ℝ => |Real.log t| ^ m) =o[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (s := -b) (m : ℝ) (by linarith))
  have hbig : (fun t : ℝ => (Nat.factorial m : ℝ)⁻¹ * |Real.log t| ^ m) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-b)) := (hlittle.const_mul_left _).isBigO
  have hnorm : (fun t : ℝ => ‖zhKernel m t‖) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    refine hbig.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have htlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
    simp [zhKernel, ht, abs_of_nonpos htlog, inv_mul_eq_div]
  exact isBigO_norm_left.mp hnorm

/-- Base case: m=0 Mellin transform is 1/s. -/
lemma mellin_zhKernel_zero (s : ℂ) (hs : 0 < s.re) : mellin (zhKernel 0) s = 1 / s := by
  rw [zhKernel_zero_eq]
  exact (hasMellin_one_Ioc hs).2

/-- Main: Mellin transform of the log-power kernel is 1/s^(m+1). -/
lemma mellin_zhKernel (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    mellin (zhKernel m) s = 1 / s ^ (m + 1) := by
  induction m generalizing s with
  | zero => simpa using mellin_zhKernel_zero s hs
  | succ m ih =>
      let a : ℝ := s.re + 1
      let b : ℝ := s.re / 2
      have hb : b < s.re := by dsimp [b]; linarith
      have hbpos : 0 < b := by dsimp [b]; linarith
      have ha : s.re < a := by dsimp [a]; linarith
      have hderiv := mellin_hasDerivAt_of_isBigO_rpow
        (f := zhKernel m) (s := s) (a := a) (b := b)
        (zhKernel_locallyIntegrable m) (zhKernel_isBigO_top m) ha
        (zhKernel_isBigO_zero m hbpos) hb
      have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
      have hderivH : HasDerivAt (fun z : ℂ => 1 / z ^ (m + 1))
          (-(m + 1 : ℂ) / s ^ (m + 2)) s := by
        have hp := (hasDerivAt_const (x := s) (c := (1 : ℂ))).div
          ((hasDerivAt_id s).pow (m + 1)) (pow_ne_zero (m + 1) hs0)
        simp only [Pi.pow_apply, id_eq, Nat.cast_add, Nat.cast_one,
          show m + 1 - 1 = m by omega] at hp
        have hval : (0 * s ^ (m + 1) - 1 * ((m + 1 : ℂ) * s ^ m * 1)) /
              (s ^ (m + 1)) ^ 2 = -(m + 1 : ℂ) / s ^ (m + 2) := by
          field_simp [hs0]
          ring
        rw [hval] at hp
        rw [show (fun z : ℂ => 1 / z ^ (m + 1)) = ((fun _ : ℂ => 1) / id ^ (m + 1)) by
          funext z
          rfl]
        exact hp
      have hrad : 0 < min b (a - s.re) := by apply lt_min <;> dsimp [b, a] <;> linarith
      have hev : (fun z : ℂ => mellin (zhKernel m) z) =ᶠ[𝓝 s]
          (fun z : ℂ => 1 / z ^ (m + 1)) := by
        filter_upwards [Metric.ball_mem_nhds s hrad] with z hz
        apply ih
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa only [sub_re] using Complex.abs_re_le_norm (z - s)
        have hzlt : |z.re - s.re| < min b (a - s.re) := lt_of_le_of_lt hre hz
        have hzlow : -b < z.re - s.re :=
          lt_of_le_of_lt (neg_le_neg (min_le_left b (a - s.re))) (neg_lt_of_abs_lt hzlt)
        linarith
      have hderivF : HasDerivAt (mellin (zhKernel m))
          (mellin (fun t : ℝ => Real.log t • zhKernel m t) s) s := hderiv.2
      have hDFeq : mellin (fun t : ℝ => Real.log t • zhKernel m t) s =
          -(m + 1 : ℂ) / s ^ (m + 2) := by
        have hc : HasDerivAt (fun z : ℂ => 1 / z ^ (m + 1))
            (mellin (fun t : ℝ => Real.log t • zhKernel m t) s) s :=
          hderivF.congr_of_eventuallyEq hev.symm
        exact hc.unique hderivH
      have hlogfun : (fun t : ℝ => Real.log t • zhKernel m t) =
          (fun t : ℝ => (-(m + 1 : ℂ)) • zhKernel (m + 1) t) := by
        funext t
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · simp [zhKernel, ht, Algebra.smul_def]
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          have hf : (Nat.factorial m : ℂ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero m
          have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          field_simp [hf, hm1]
          ring
        · simp [zhKernel, ht]
      have hlogMellin : mellin (fun t : ℝ => Real.log t • zhKernel m t) s =
          -(m + 1 : ℂ) * mellin (zhKernel (m + 1)) s := by
        rw [hlogfun]
        simpa [smul_eq_mul] using mellin_const_smul (zhKernel (m + 1)) s (-(m + 1 : ℂ))
      have hcancel : (-(m + 1 : ℂ)) ≠ 0 := by
        apply neg_ne_zero.mpr
        exact_mod_cast Nat.succ_ne_zero m
      have heq : -(m + 1 : ℂ) * mellin (zhKernel (m + 1)) s =
          -(m + 1 : ℂ) * (1 / s ^ (m + 2)) := by
        rw [← hlogMellin, hDFeq]
        ring
      exact mul_left_cancel₀ hcancel heq

/-- Vertical integrability of the high-order kernel 1/s^(m+1) on the line Re s = c.
    Here m ≥ 1 so the exponent m+1 > 2 gives decay faster than 1/y^2. -/
lemma verticalIntegrable_inv_pow (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (fun s : ℂ => 1 / s ^ (m + 1)) c := by
  rw [Complex.VerticalIntegrable]
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    linarith
  have hm1' : (Module.finrank ℝ ℝ : ℝ) < (m : ℝ) + 1 := by simpa using hm1
  have hg0 : Integrable (fun y : ℝ => ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (m : ℝ) + 1) hm1')
  let δ : ℝ := min 1 (c ^ 2)
  have hδpos : 0 < δ := by dsimp [δ]; exact lt_min zero_lt_one (sq_pos_of_pos hc)
  have hg : Integrable (fun y : ℝ => δ ^ (-((m : ℝ) + 1) / 2) *
      ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) := hg0.const_mul _
  refine hg.mono' ?_ ?_
  · measurability
  · filter_upwards [] with y
    have hcsq : δ ≤ c ^ 2 := by dsimp [δ]; exact min_le_right _ _
    have hδone : δ ≤ 1 := by dsimp [δ]; exact min_le_left _ _
    have hy2nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    have hδy : δ * y ^ 2 ≤ y ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδone hy2nonneg
    have hbase : δ * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
      nlinarith
    have hbasepos : 0 < δ * (1 + y ^ 2) := by positivity
    let z : ℂ := (c : ℂ) + (y : ℂ) * I
    have hzcomplex : z ≠ 0 := by
      intro hz0
      have hre := congrArg Complex.re hz0
      dsimp [z] at hre
      simp at hre
      linarith
    have hnormsq : ‖z‖ ^ 2 = c ^ 2 + y ^ 2 := by
      dsimp [z]
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    have hc2y2pos : 0 < c ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hc, sq_nonneg y]
    have hnormpow : ‖z‖ ^ (m + 1) = (c ^ 2 + y ^ 2) ^ (((m : ℝ) + 1) / 2) := by
      have hsqrt : ‖z‖ = Real.sqrt (c ^ 2 + y ^ 2) := by
        calc
          ‖z‖ = |‖z‖| := (abs_of_nonneg (norm_nonneg z)).symm
          _ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq_eq_abs ‖z‖).symm
          _ = Real.sqrt (c ^ 2 + y ^ 2) := by rw [hnormsq]
      rw [hsqrt, Real.sqrt_eq_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc2y2pos)]
      congr 1
      push_cast
      ring
    have hexpneg : -((m : ℝ) + 1) / 2 ≤ 0 := by linarith
    calc
      ‖1 / ((c : ℂ) + (y : ℂ) * I) ^ (m + 1)‖
          = 1 / ‖z‖ ^ (m + 1) := by
              dsimp [z]
              rw [norm_div, norm_one, norm_pow]
      _ = 1 / (c ^ 2 + y ^ 2) ^ (((m : ℝ) + 1) / 2) := by rw [hnormpow]
      _ = (c ^ 2 + y ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
              rw [one_div, ← Real.rpow_neg (le_of_lt hc2y2pos)]
              congr 1
              ring
      _ ≤ (δ * (1 + y ^ 2)) ^ (-((m : ℝ) + 1) / 2) := by
              exact Real.rpow_le_rpow_of_nonpos hbasepos hbase hexpneg
      _ = δ ^ (-((m : ℝ) + 1) / 2) * ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
              rw [Real.mul_rpow (le_of_lt hδpos) (by positivity : 0 ≤ 1 + y ^ 2)]

/-- MellinConvergent of the kernel on the line Re s = c > 0. -/
lemma zhKernel_mellinConvergent (m : ℕ) (c : ℝ) (hc : 0 < c) :
    MellinConvergent (zhKernel m) (c : ℂ) := by
  exact mellinConvergent_of_isBigO_rpow
    (zhKernel_locallyIntegrable m)
    (zhKernel_isBigO_top (m := m) (a := c + 1)) (by norm_num)
    (zhKernel_isBigO_zero m (by linarith : 0 < c / 2)) (by simp; linarith)

/-- The kernel is continuous at any x in (0,1). -/
lemma zhKernel_continuousAt (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousAt (zhKernel m) x := by
  have hev : zhKernel m =ᶠ[𝓝 x]
      (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    simp [zhKernel, ht.1, ht.2.le]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hev
  fun_prop (disch := aesop)

/-- Value of the kernel on (0,1). -/
lemma zhKernel_of_mem (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    zhKernel m x = ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ) := by
  simp [zhKernel, hx0, hx1]

/-- On the line Re s = c > 0, the Mellin transform of the kernel equals 1/s^(m+1). -/
lemma mellin_zhKernel_on_line (m : ℕ) (c : ℝ) (hc : 0 < c) (y : ℝ) :
    mellin (zhKernel m) ((c : ℂ) + (y : ℂ) * I) =
      1 / ((c : ℂ) + (y : ℂ) * I) ^ (m + 1) := by
  apply mellin_zhKernel
  simp [hc]

/-- Mellin inversion of the explicit kernel 1/s^(m+1) at x in (0,1). -/
lemma mellinInv_kernel (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x =
      ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ) := by
  -- (1) VerticalIntegrable for the actual Mellin transform, transferred from Phase B
  have hFf : VerticalIntegrable (mellin (zhKernel m)) c := by
    rw [Complex.VerticalIntegrable]
    have hb := verticalIntegrable_inv_pow m hm c hc
    rw [Complex.VerticalIntegrable] at hb
    refine hb.congr ?_
    filter_upwards [] with y
    symm
    exact mellin_zhKernel_on_line m c hc y
  -- (2) mellinInv_mellin_eq applied to the kernel
  have hMinv : mellinInv c (mellin (zhKernel m)) x = zhKernel m x :=
    mellinInv_mellin_eq c (zhKernel m) hx0 (zhKernel_mellinConvergent m c hc)
      hFf (zhKernel_continuousAt m hx0 hx1)
  -- (3) the explicit function agrees with mellin(kernel) on the integration line
  have hfun : mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x =
      mellinInv c (mellin (zhKernel m)) x := by
    rw [mellinInv, mellinInv]
    congr 2
    funext y
    rw [mellin_zhKernel_on_line m c hc y]
  rw [hfun, hMinv, zhKernel_of_mem m hx0 hx1.le]

/-- The Mellin-inversion integrand is integrable: ‖x^{-(c+iy)}‖ = x^{-c} is a constant
    (x > 0), so integrability follows from Phase B. -/
lemma mellinInv_integrand_integrable (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) :
    Integrable (fun y : ℝ => (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1))) := by
  have hb := verticalIntegrable_inv_pow m hm c hc
  rw [Complex.VerticalIntegrable] at hb
  -- ‖x^{-(c+iy)}‖ = x^{-c}, a constant; use mono' with the Phase B bound scaled
  have hg : Integrable (fun y : ℝ => x ^ (-c) * ‖1 / (c + y * I) ^ (m + 1)‖) :=
    hb.norm.const_mul (x ^ (-c))
  refine hg.mono' ?_ ?_
  · measurability
  · filter_upwards [] with y
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    exact le_rfl

/-- The truncated interval integral of the Mellin-inversion integrand tends to the
    full Mellin inverse as T → ∞. -/
lemma contour_tendsto_mellinInv (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi : ℂ)) *
        ∫ t in -T..T, (x : ℂ) ^ (-(c + t * I)) * (1 / (c + t * I) ^ (m + 1)))
      atTop (𝓝 ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ)) := by
  have hint := mellinInv_integrand_integrable m hm c hc hx0
  have htend := intervalIntegral_tendsto_integral hint
    (tendsto_neg_atTop_atBot : Tendsto (fun T : ℝ => -T) atTop atBot) tendsto_id
  have hscaled : Tendsto (fun T : ℝ => (1 / (2 * Real.pi : ℂ)) *
        ∫ t in -T..T, (x : ℂ) ^ (-(c + t * I)) * (1 / (c + t * I) ^ (m + 1)))
      atTop (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1)))) := by
    simpa using htend.const_mul (1 / (2 * Real.pi : ℂ))
  have hscalar : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by norm_num
  have hmell : (1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1)) =
      mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x := by
    rw [mellinInv]
    simp_rw [smul_eq_mul]
    rw [hscalar]
    congr 1
  rw [hmell] at hscaled
  have hkern := mellinInv_kernel m hm c hc hx0 hx1
  rw [hkern] at hscaled
  exact hscaled

/-- For m ≥ 1, the kernel (-log t)^m/m! · 1_{(0,1]}(t) is continuous at every t > 0. -/
lemma zhKernel_continuousAt_pos (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (zhKernel m) x := by
  have hm0 : m ≠ 0 := by omega
  rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
  · exact zhKernel_continuousAt m hx hx1
  · subst x
    -- continuity at 1: |zhKernel| ≤ |(-log t)^m/m!| → 0
    let u : ℝ → ℂ := fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)
    have hu_cont : ContinuousAt u 1 := by
      dsimp [u]
      fun_prop
    have hu0 : u 1 = 0 := by simp [u, hm0]
    have hu_tend : Tendsto (fun t => ‖u t‖) (𝓝 1) (𝓝 0) := by
      simpa [hu0] using hu_cont.norm.tendsto
    have hle : ∀ᶠ t in 𝓝 (1 : ℝ), ‖zhKernel m t‖ ≤ ‖u t‖ := by
      filter_upwards [] with t
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
      · simp [zhKernel, ht, u]
      · simp [zhKernel, ht]
    have hs : Tendsto (fun t => ‖zhKernel m t‖) (𝓝 1) (𝓝 0) := by
      exact squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _) hle hu_tend
    have hval : zhKernel m 1 = 0 := by simp [zhKernel, hm0]
    have hz : Tendsto (zhKernel m) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hs)
    simpa [ContinuousAt, hval] using hz
  · -- x > 1: eventually the kernel is 0
    have hev : zhKernel m =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hx1] with t ht
      have ht' : 1 < t := ht
      simp [zhKernel, not_le_of_gt ht']
    exact continuousAt_const.congr_of_eventuallyEq hev

/-- Mellin inversion of the explicit kernel at every x > 0. -/
lemma mellinInv_kernel_all (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x = zhKernel m x := by
  have hFf : VerticalIntegrable (mellin (zhKernel m)) c := by
    rw [Complex.VerticalIntegrable]
    have hb := verticalIntegrable_inv_pow m hm c hc
    rw [Complex.VerticalIntegrable] at hb
    refine hb.congr ?_
    filter_upwards [] with y
    symm
    exact mellin_zhKernel_on_line m c hc y
  have hMinv : mellinInv c (mellin (zhKernel m)) x = zhKernel m x :=
    mellinInv_mellin_eq c (zhKernel m) hx (zhKernel_mellinConvergent m c hc)
      hFf (zhKernel_continuousAt_pos m hm hx)
  have hfun : mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x =
      mellinInv c (mellin (zhKernel m)) x := by
    rw [mellinInv, mellinInv]
    congr 2
    funext y
    rw [mellin_zhKernel_on_line m c hc y]
  rw [hfun, hMinv]

/-- For positive reals, (x:ℂ)^s = exp(s * log x). -/
lemma cpow_pos_eq_exp (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = Complex.exp (s * (Real.log x : ℂ)) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
  rw [ofReal_log hx.le]
  ring

/-- Core cpow factorization. -/
lemma cpow_factor_core (r d D : ℝ) (hr : 0 < r) (hd : 0 < d) (hD : 0 < D) (s : ℂ) :
    ((r : ℂ) ^ s)⁻¹ * ((D / d : ℝ) : ℂ) ^ s = ((d * r / D : ℝ) : ℂ) ^ (-s) := by
  rw [cpow_pos_eq_exp r hr s, cpow_pos_eq_exp (D/d) (div_pos hD hd) s,
      cpow_pos_eq_exp (d*r/D) (div_pos (mul_pos hd hr) hD) (-s)]
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  rw [Real.log_div hD.ne' hd.ne', Real.log_div (mul_ne_zero hd.ne' hr.ne') hD.ne']
  rw [Real.log_mul hd.ne' hr.ne']
  push_cast
  ring

/-- A single L-series term times the contour kernel equals (a_r/r) · x_r^{-s} / s^{m+1},
    where x_r = dr/D.  This is the linchpin of the Phase D sum-integral interchange. -/
lemma contour_term_factor {k : ℕ} (h : Fin k → ℕ) (d r : ℕ) (hd : d ≠ 0) (hr : r ≠ 0)
    (D : ℝ) (hD : 0 < D) (s : ℂ) :
    LSeries.term (zhangA1Series h d) (1 + s) r * (D / (d : ℝ) : ℂ) ^ s / s ^ (zhangK + zhangL0 + 1) =
      (zhangA1Series h d r / (r : ℂ)) * (((d : ℝ) * r / D : ℝ) : ℂ) ^ (-s) /
        s ^ (zhangK + zhangL0 + 1) := by
  rw [LSeries.term_of_ne_zero hr]
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hrne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hrpos.ne'
  have hcore := cpow_factor_core (r : ℝ) (d : ℝ) D hrpos hdpos hD s
  have hpow : ((r : ℂ) ^ (1 + s)) = (r : ℂ) * (r : ℂ) ^ s := by
    rw [cpow_add _ _ hrne, cpow_one]
  rw [hpow]
  rw [show (D / (d : ℝ) : ℂ) = ((D / (d : ℝ) : ℝ) : ℂ) by norm_num]
  rw [← hcore]
  norm_num
  ring

noncomputable def zhFubiniTerm {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ) (c t : ℝ) : ℂ :=
  LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r *
    (zhangD x / (d : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) /
      ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)

-- coefficient bounds (local, avoid duplicate zhangA1Series from PerronIntegral)
lemma zhNu_le_self {k : ℕ} (h : Fin k → ℕ) {p : ℕ} (hp : p.Prime) : zhangNu h p ≤ p := by
  unfold zhangNu
  have hpp : 0 < p := hp.pos
  have hsub : (Finset.univ.image (fun i : Fin k => h i % p)) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    obtain ⟨i, rfl⟩ := hx
    exact Nat.mod_lt _ hpp
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range p)

lemma zhVarphi1_le_self {k : ℕ} (h : Fin k → ℕ) {n : ℕ} (hn : n ≠ 0) : zhangVarphi1 h n ≤ n := by
  classical
  unfold zhangVarphi1
  have hprod : (∏ p ∈ n.primeFactors, zhangNu h p) ≤ ∏ p ∈ n.primeFactors, p := by
    apply Finset.prod_le_prod
    · intro p hp; exact Nat.zero_le _
    · intro p hp; exact zhNu_le_self h (Nat.prime_of_mem_primeFactors hp)
  exact le_trans hprod (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))

lemma zhA1_coeff_norm_le {k : ℕ} (h : Fin k → ℕ) (d n : ℕ) (hn : n ≠ 0) :
    ‖zhangA1Series h d n‖ ≤ (n : ℝ) := by
  unfold zhangA1Series
  split_ifs
  · rw [norm_mul, Complex.norm_intCast]
    have hv : ‖(zhangVarphi1 h n : ℂ)‖ ≤ (n : ℝ) := by
      rw [Complex.norm_natCast]; exact_mod_cast zhVarphi1_le_self h hn
    have hm : |ArithmeticFunction.moebius n| ≤ (1 : ℝ) := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one : |ArithmeticFunction.moebius n| ≤ 1)
    have hmul := mul_le_mul hm hv (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    norm_num at hmul ⊢
    exact hmul
  · simp [hn]

lemma zhTermSummable {k : ℕ} (h : Fin k → ℕ) (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (zhangA1Series h d) (1 + s) := by
  have hb : ∃ C : ℝ, ∀ n ≠ 0, ‖zhangA1Series h d n‖ ≤ C * (n : ℝ) ^ (2 - 1 : ℝ) := by
    refine ⟨1, ?_⟩
    intro n hn
    norm_num
    exact zhA1_coeff_norm_le h d n hn
  have hx : (2 : ℝ) < (1 + s).re := by change (2 : ℝ) < 1 + s.re; linarith
  exact LSeriesSummable_of_le_const_mul_rpow hx hb

lemma integrand_eq_tsum {k : ℕ} (h : Fin k → ℕ) (x d : ℕ) (c t : ℝ) :
    zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * I) =
      ∑' r : ℕ, zhFubiniTerm h x d r c t := by
  unfold zhangLemma2IntegrandFull zhFubiniTerm
  rw [LSeries]
  rw [tsum_div_const]
  rw [tsum_mul_right]

lemma zhFubiniTerm_eq_contour {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ) (hd : d ≠ 0)
    (hr : r ≠ 0) (hx : x ≠ 0) (c t : ℝ) :
    zhFubiniTerm h x d r c t =
      (zhangA1Series h d r / (r : ℂ)) *
        (((d : ℝ) * r / zhangD x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) /
          ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1) := by
  unfold zhFubiniTerm
  exact contour_term_factor h d r hd hr (zhangD x) (by
    dsimp [zhangD]
    have hxr : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
    positivity) ((c : ℂ) + (t : ℂ) * I)

lemma zhFubiniTerm_norm {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) (hr : r ≠ 0) (c t : ℝ) :
    ‖zhFubiniTerm h x d r c t‖ =
      ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r‖ *
        (zhangD x / (d : ℝ)) ^ c / ‖((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖ := by
  unfold zhFubiniTerm
  rw [norm_div, norm_mul]
  have hDpos : 0 < zhangD x / (d : ℝ) := by
    dsimp [zhangD]
    have hxr : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
    positivity
  rw [← ofReal_div]
  rw [norm_cpow_eq_rpow_re_of_pos hDpos]
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero,
    mul_one, zero_mul, add_zero]
  ring_nf

/-- Integrability of a single summand on the whole line. -/
lemma zhFubiniTerm_integrable {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => zhFubiniTerm h x d r c t) := by
  by_cases hr : r = 0
  · subst r
    simp [zhFubiniTerm]
  · have hm : 1 ≤ zhangK + zhangL0 := by norm_num [zhangK, zhangL0]
    have hbase : Integrable (fun t : ℝ =>
        1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)) := by
      change Integrable (fun t : ℝ =>
        (fun s : ℂ => 1 / s ^ (zhangK + zhangL0 + 1)) ((c : ℂ) + (t : ℂ) * I))
      exact verticalIntegrable_inv_pow (zhangK + zhangL0) hm c hc
    have hnorm_int : Integrable (fun t : ℝ =>
        ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) := hbase.norm
    let A : ℝ := ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
      (zhangD x / (d : ℝ)) ^ c
    have hdom : Integrable (fun t : ℝ => A * ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) :=
      hnorm_int.const_mul A
    have hden_ne : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1) ≠ 0 := by
      intro t
      apply pow_ne_zero
      intro hz
      have hre := congrArg Complex.re hz
      simp at hre
      linarith
    have hterm_cont : Continuous (fun t : ℝ =>
        LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r) := by
      by_cases hr0 : r = 0
      · subst r
        simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
      · have hfun : (fun t : ℝ => LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r) =
            (fun t : ℝ => zhangA1Series h d r / (r : ℂ) ^ (1 + ((c : ℂ) + (t : ℂ) * I))) := by
          funext t
          rw [LSeries.term_of_ne_zero hr0]
        rw [hfun]
        apply Continuous.div
        · fun_prop
        · apply Continuous.const_cpow
          · fun_prop
          · left
            exact_mod_cast (Nat.pos_of_ne_zero hr0).ne'
        · intro t
          rw [cpow_ne_zero_iff]
          left
          exact_mod_cast (Nat.pos_of_ne_zero hr0).ne'
    have hbase_cont : Continuous (fun t : ℝ =>
        (zhangD x / (d : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) := by
      apply Continuous.const_cpow
      · fun_prop
      · left
        rw [← ofReal_div]
        apply ofReal_ne_zero.mpr
        have hxr : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
        have hdr : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
        dsimp [zhangD, zhangVarpi]
        positivity
    have hden_cont : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)) := by
      fun_prop
    have hcont : Continuous (fun t : ℝ => zhFubiniTerm h x d r c t) := by
      unfold zhFubiniTerm
      exact (hterm_cont.mul hbase_cont).div hden_cont hden_ne
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [zhFubiniTerm_norm h x d r hd hx hr c t]
    -- need: ‖term(1+s)‖ * (D/d)^c / ‖s^(m+1)‖ ≤ A * ‖1/s^(m+1)‖
    have hterm : ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r‖ =
        ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ := by
      by_cases hr0 : r = 0
      · subst r; simp
      · rw [LSeries.term_of_ne_zero hr0, LSeries.term_of_ne_zero hr0]
        rw [norm_div, norm_div]
        congr 1
        rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr0),
            norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr0)]
        congr 1
        simp
    rw [hterm]
    rw [norm_div]
    simp only [norm_one]
    dsimp [A]
    rw [div_eq_mul_inv, one_div]

-- shorthand: m = zhangK + zhangL0, s(t) = c + t i

/-- Sup of ‖1/s^(m+1)‖ integral: the full-line integral norm is finite. -/
lemma inv_pow_line_integral_norm_finite (c : ℝ) (hc : 0 < c) :
    ‖∫ t : ℝ, ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖‖ > 0 ∨
    (∫ t : ℝ, ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) ≥ 0 := by
  right
  exact integral_nonneg (fun t => norm_nonneg _)

/-- The integral of the norm of one summand is bounded by a summable sequence. -/
lemma zhFubiniTerm_integral_norm_bound {k : ℕ} (h : Fin k → ℕ) (x d : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ r : ℕ, ∫ t : ℝ, ‖zhFubiniTerm h x d r c t‖ ≤
        ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
          (zhangD x / (d : ℝ)) ^ c * C0 := by
  let C0 : ℝ := ∫ t : ℝ, ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖
  refine ⟨C0, integral_nonneg (fun t => norm_nonneg _), ?_⟩
  intro r
  by_cases hr : r = 0
  · subst r
    simp [zhFubiniTerm, C0]
  · have hnormeq : (fun t : ℝ => ‖zhFubiniTerm h x d r c t‖) =
        (fun t : ℝ => ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r‖ *
          (zhangD x / (d : ℝ)) ^ c * ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) := by
      funext t
      rw [zhFubiniTerm_norm h x d r hd hx hr c t]
      rw [norm_div, norm_one, div_eq_mul_inv, one_div]
    rw [hnormeq]
    -- term norm is independent of t
    have htermconst : ∀ t : ℝ,
        ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r‖ =
        ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ := by
      intro t
      rw [LSeries.term_of_ne_zero hr, LSeries.term_of_ne_zero hr]
      rw [norm_div, norm_div]
      congr 1
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr),
          norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr)]
      congr 1
      simp
    simp_rw [htermconst]
    -- ∫ A * B * g = A * B * ∫ g
    rw [show (fun t : ℝ => ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
          (zhangD x / (d : ℝ)) ^ c * ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) =
        (fun t : ℝ => (‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
          (zhangD x / (d : ℝ)) ^ c) * ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) by rfl]
    rw [integral_const_mul]

/-- Summability of the integral-of-norm sequence. -/
lemma zhFubiniIntegralNorm_summable {k : ℕ} (h : Fin k → ℕ) (x d : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) (c : ℝ) (hc : 1 < c) :
    Summable (fun r : ℕ => ∫ t : ℝ, ‖zhFubiniTerm h x d r c t‖) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨C0, hC0, hbound⟩ := zhFubiniTerm_integral_norm_bound h x d hd hx c hc0
  have hs_term : Summable (fun r : ℕ =>
      ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖) := by
    have hz : LSeriesSummable (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) :=
      zhTermSummable h d (by simpa using hc)
    exact summable_norm_iff.mpr hz
  have hs_bound : Summable (fun r : ℕ =>
      ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
        ((zhangD x / (d : ℝ)) ^ c * C0)) := hs_term.mul_right _
  refine Summable.of_nonneg_of_le (fun r => integral_nonneg (fun t => norm_nonneg _)) ?_ hs_bound
  intro r
  calc
    ∫ t : ℝ, ‖zhFubiniTerm h x d r c t‖ ≤
        ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
          (zhangD x / (d : ℝ)) ^ c * C0 := hbound r
    _ = ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ *
        ((zhangD x / (d : ℝ)) ^ c * C0) := by ring

/-- Whole-line Fubini: the integral of the tsum equals the tsum of the integrals. -/
lemma zhFubini_integral_tsum {k : ℕ} (h : Fin k → ℕ) (x d : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) (c : ℝ) (hc : 1 < c) :
    (∑' r : ℕ, ∫ t : ℝ, zhFubiniTerm h x d r c t) =
      ∫ t : ℝ, zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * I) := by
  rw [integral_tsum_of_summable_integral_norm
    (fun r => zhFubiniTerm_integrable h x d r hd hx c (by linarith : 0 < c))
    (zhFubiniIntegralNorm_summable h x d hd hx c hc)]
  congr 1
  funext t
  rw [integrand_eq_tsum h x d c t]

/-- Each Fubini summand is a continuous function of the height t. -/
lemma zhFubiniTerm_continuous {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ)
    (hd : d ≠ 0) (hx : x ≠ 0) (c : ℝ) (hc : 0 < c) :
    Continuous (fun t : ℝ => zhFubiniTerm h x d r c t) := by
  by_cases hr : r = 0
  · subst r
    simpa [zhFubiniTerm] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
  · have hden_ne : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1) ≠ 0 := by
      intro t
      apply pow_ne_zero
      intro hz
      have hre := congrArg Complex.re hz
      simp at hre
      linarith
    have hterm_cont : Continuous (fun t : ℝ =>
        LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r) := by
      have hfun : (fun t : ℝ => LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r) =
          (fun t : ℝ => zhangA1Series h d r / (r : ℂ) ^ (1 + ((c : ℂ) + (t : ℂ) * I))) := by
        funext t
        rw [LSeries.term_of_ne_zero hr]
      rw [hfun]
      apply Continuous.div
      · fun_prop
      · apply Continuous.const_cpow
        · fun_prop
        · left
          exact_mod_cast (Nat.pos_of_ne_zero hr).ne'
      · intro t
        rw [cpow_ne_zero_iff]
        left
        exact_mod_cast (Nat.pos_of_ne_zero hr).ne'
    have hbase_cont : Continuous (fun t : ℝ =>
        (zhangD x / (d : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) := by
      apply Continuous.const_cpow
      · fun_prop
      · left
        rw [← ofReal_div]
        apply ofReal_ne_zero.mpr
        have hxr : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
        have hdr : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
        dsimp [zhangD, zhangVarpi]
        positivity
    have hden_cont : Continuous (fun t : ℝ =>
        ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)) := by
      fun_prop
    unfold zhFubiniTerm
    exact (hterm_cont.mul hbase_cont).div hden_cont hden_ne

/-- The norm of a Dirichlet-series term is independent of the imaginary height. -/
lemma zhTermNorm_eq_zero {k : ℕ} (h : Fin k → ℕ) (d r : ℕ) (c t : ℝ) :
    ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) r‖ =
      ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖ := by
  by_cases hr : r = 0
  · subst r
    simp
  · rw [LSeries.term_of_ne_zero hr, LSeries.term_of_ne_zero hr]
    rw [norm_div, norm_div]
    congr 1
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr),
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr)]
    congr 1
    simp

/-- The whole Perron integrand is integrable on the real line when c > 1. -/
lemma zhIntegrand_integrable {k : ℕ} (h : Fin k → ℕ) (x d : ℕ)
    (hd : d ≠ 0) (hx : x ≠ 0) (c : ℝ) (hc : 1 < c) :
    Integrable (fun t : ℝ => zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * I)) := by
  have hc0 : 0 < c := by linarith
  have hm : 1 ≤ zhangK + zhangL0 := by norm_num [zhangK, zhangL0]
  let B : ℝ := ∑' r : ℕ,
    ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖
  have hs0 : Summable (fun r : ℕ =>
      ‖LSeries.term (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) r‖) := by
    have hz : LSeriesSummable (zhangA1Series h d) (1 + ((c : ℂ) + (0 : ℂ) * I)) :=
      zhTermSummable h d (by simpa using hc)
    exact summable_norm_iff.mpr hz
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact tsum_nonneg (fun r => norm_nonneg _)
  have hDpos : 0 < zhangD x / (d : ℝ) := by
    dsimp [zhangD, zhangVarpi]
    have hxpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
    have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
    positivity
  have hbase_int : Integrable (fun t : ℝ =>
      ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) := by
    have hb := verticalIntegrable_inv_pow (zhangK + zhangL0) hm c hc0
    rw [Complex.VerticalIntegrable] at hb
    exact hb.norm
  let C : ℝ := B * (zhangD x / (d : ℝ)) ^ c
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hBnonneg (Real.rpow_nonneg hDpos.le c)
  have hdom : Integrable (fun t : ℝ =>
      C * ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) :=
    hbase_int.const_mul C
  refine hdom.mono' ?_ ?_
  · have hfun : (fun t : ℝ => zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ => ∑' r : ℕ, zhFubiniTerm h x d r c t) := by
      funext t
      rw [integrand_eq_tsum]
    rw [hfun]
    exact Measurable.aestronglyMeasurable (Measurable.tsum (fun r =>
      (zhFubiniTerm_continuous h x d r hd hx c hc0).measurable))
  · filter_upwards with t
    let s : ℂ := (c : ℂ) + (t : ℂ) * I
    have hs : 1 < s.re := by dsimp [s]; simp; linarith
    have hsumm_t : Summable (fun r : ℕ => ‖LSeries.term (zhangA1Series h d) (1 + s) r‖) := by
      exact summable_norm_iff.mpr (zhTermSummable h d hs)
    have hnorm_series : ‖LSeries (zhangA1Series h d) (1 + s)‖ ≤
        ∑' r : ℕ, ‖LSeries.term (zhangA1Series h d) (1 + s) r‖ := by
      simpa [LSeries] using (norm_tsum_le_tsum_norm hsumm_t)
    have htsum_eq : (∑' r : ℕ, ‖LSeries.term (zhangA1Series h d) (1 + s) r‖) = B := by
      dsimp [B, s]
      apply tsum_congr
      intro r
      exact zhTermNorm_eq_zero h d r c t
    rw [htsum_eq] at hnorm_series
    have hnum_bound : ‖LSeries (zhangA1Series h d) (1 + s) *
        (((zhangD x / (d : ℝ) : ℝ) : ℂ) ^ s)‖ ≤ C := by
      rw [norm_mul]
      rw [norm_cpow_eq_rpow_re_of_pos hDpos]
      dsimp [s, C]
      simp only [ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero, mul_one]
      ring_nf
      dsimp [s] at hnorm_series
      simpa [div_eq_mul_inv, mul_comm, add_assoc] using
        (mul_le_mul_of_nonneg_right hnorm_series (Real.rpow_nonneg hDpos.le c))
    have hden_ne : s ^ (zhangK + zhangL0 + 1) ≠ 0 := by
      apply pow_ne_zero
      dsimp [s]
      intro hz
      have hre := congrArg Complex.re hz
      simp at hre
      linarith
    have hden_pos : 0 < ‖s ^ (zhangK + zhangL0 + 1)‖ := norm_pos_iff.mpr hden_ne
    dsimp [s] at hnum_bound hden_ne hden_pos ⊢
    unfold zhangLemma2IntegrandFull
    rw [norm_div]
    rw [← ofReal_div]
    have hnorm_one : ‖1 / ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖ =
        1 / ‖((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖ := by
      rw [norm_div, norm_one]
    rw [hnorm_one]
    calc
      ‖LSeries (zhangA1Series h d) (1 + ((c : ℂ) + (t : ℂ) * I)) *
          (((zhangD x / (d : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I))‖ /
          ‖((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖ ≤
        C / ‖((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖ :=
          div_le_div_of_nonneg_right hnum_bound hden_pos.le
      _ = C * (1 / ‖((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)‖) := by
          rw [div_eq_mul_one_div]

/-- The whole-line integral of x^{-(c+iy)} / (c+iy)^{m+1} equals 2π · zhKernel m x, for x>0. -/
lemma contour_kernel_integral_all (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    (∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) / (c + y * I) ^ (m + 1)) =
      (2 * Real.pi : ℂ) * zhKernel m x := by
  have hscalar : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by norm_num
  have hmell : (1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1)) =
      mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x := by
    rw [mellinInv]
    simp_rw [smul_eq_mul]
    rw [hscalar]
    congr 1
  have hfun : (fun y : ℝ => (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1))) =
      (fun y : ℝ => (x : ℂ) ^ (-(c + y * I)) / (c + y * I) ^ (m + 1)) := by
    funext y
    rw [one_div, div_eq_mul_inv]
  rw [hfun] at hmell
  have hkernel := mellinInv_kernel_all m hm c hc hx
  rw [hkernel] at hmell
  -- hmell : (1/2π) * integral = zhKernel m x
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_pos]
  have hcancel : (2 * Real.pi : ℂ) * (1 / (2 * Real.pi : ℂ)) = 1 := by
    field_simp [h2pi]
  calc
    (∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) / (c + y * I) ^ (m + 1)) =
        1 * (∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) / (c + y * I) ^ (m + 1)) := by
      rw [one_mul]
    _ = ((2 * Real.pi : ℂ) * (1 / (2 * Real.pi : ℂ))) *
          (∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) / (c + y * I) ^ (m + 1)) := by
      rw [hcancel]
    _ = (2 * Real.pi : ℂ) * ((1 / (2 * Real.pi : ℂ)) *
          ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) / (c + y * I) ^ (m + 1)) := by
      rw [mul_assoc]
    _ = (2 * Real.pi : ℂ) * zhKernel m x := by rw [hmell]

/-- Integral of a single zhFubiniTerm (r ≠ 0, x ≠ 0, 1<c). -/
lemma zhFubiniTerm_integral_eq {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) (hr : r ≠ 0) (c : ℝ) (hc : 1 < c) :
    (∫ t : ℝ, zhFubiniTerm h x d r c t) =
      (zhangA1Series h d r / (r : ℂ)) * (2 * Real.pi : ℂ) *
        zhKernel (zhangK + zhangL0) (((d : ℝ) * r / zhangD x)) := by
  have hc0 : 0 < c := by linarith
  have hm : 1 ≤ zhangK + zhangL0 := by norm_num [zhangK, zhangL0]
  have hcontour : (fun t : ℝ => zhFubiniTerm h x d r c t) =
      (fun t : ℝ => (zhangA1Series h d r / (r : ℂ)) *
        (((d : ℝ) * r / zhangD x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) /
          ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)) := by
    funext t
    exact zhFubiniTerm_eq_contour h x d r hd hr hx c t
  rw [hcontour]
  -- pull out constant (a_r/r)
  rw [show (fun t : ℝ => (zhangA1Series h d r / (r : ℂ)) *
        (((d : ℝ) * r / zhangD x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) /
          ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1)) =
      (fun t : ℝ => (zhangA1Series h d r / (r : ℂ)) *
        ((((d : ℝ) * r / zhangD x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) /
          ((c : ℂ) + (t : ℂ) * I) ^ (zhangK + zhangL0 + 1))) by
    funext t; ring]
  rw [integral_const_mul]
  have hxr : 0 < (d : ℝ) * r / zhangD x := by
    have hdr : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    have hrr : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    dsimp [zhangD]
    have hxx : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
    positivity
  have hk := contour_kernel_integral_all (zhangK + zhangL0) hm c hc0 hxr
  -- m+1 matches zhangK + zhangL0 + 1
  rw [show zhangK + zhangL0 + 1 = (zhangK + zhangL0) + 1 by omega]
  rw [hk]
  ring



/-- For a positive modulus and residue, the Perron kernel at dr/D is exactly
    the paper's g(D, dr), including the endpoint dr = D. -/
lemma zhKernel_eq_zhangG {x d r : ℕ}
    (hx : x ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) :
    zhKernel (zhangK + zhangL0) (((d : ℝ) * (r : ℝ) / zhangD x)) =
      (zhangG x (d * r) : ℂ) := by
  have hm0 : zhangK + zhangL0 ≠ 0 := by norm_num [zhangK, zhangL0]
  have hxpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hDpos : 0 < zhangD x := by
    dsimp [zhangD, zhangVarpi]
    positivity
  have hdrpos : 0 < (d : ℝ) * (r : ℝ) := by
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) (by exact_mod_cast Nat.pos_of_ne_zero hr)
  have hcast : ((d * r : ℕ) : ℝ) = (d : ℝ) * (r : ℝ) := by norm_num
  by_cases hlt : ((d * r : ℕ) : ℝ) < zhangD x
  · have hypos : 0 < (d : ℝ) * (r : ℝ) / zhangD x := div_pos hdrpos hDpos
    have hyle : (d : ℝ) * (r : ℝ) / zhangD x ≤ 1 := by
      rw [div_le_one hDpos]
      simpa [hcast] using hlt.le
    rw [zhKernel, Set.indicator_of_mem (by exact ⟨hypos, hyle⟩)]
    rw [zhangG, if_pos hlt]
    rw [hcast]
    have hlog : - Real.log ((d : ℝ) * (r : ℝ) / zhangD x) =
        Real.log (zhangD x / ((d : ℝ) * (r : ℝ))) := by
      rw [Real.log_div (ne_of_gt hDpos) (ne_of_gt hdrpos)]
      rw [Real.log_div (ne_of_gt hdrpos) (ne_of_gt hDpos)]
      ring
    have hreal :
        (- Real.log ((d : ℝ) * (r : ℝ) / zhangD x)) ^ (zhangK + zhangL0) /
            (Nat.factorial (zhangK + zhangL0) : ℝ) =
          Real.log (zhangD x / ((d : ℝ) * (r : ℝ))) ^ (zhangK + zhangL0) /
            (Nat.factorial (zhangK + zhangL0) : ℝ) := by
      rw [hlog]
    exact_mod_cast hreal
  · have hge : zhangD x ≤ (d : ℝ) * (r : ℝ) := by
      simpa [hcast] using (le_of_not_gt hlt)
    have hyge : 1 ≤ (d : ℝ) * (r : ℝ) / zhangD x := by
      rw [le_div_iff₀ hDpos]
      simpa using hge
    rw [zhKernel]
    by_cases hymem : ((d : ℝ) * (r : ℝ) / zhangD x) ∈ Set.Ioc (0 : ℝ) 1
    · have hyeq : (d : ℝ) * (r : ℝ) / zhangD x = 1 := le_antisymm hymem.2 hyge
      rw [Set.indicator_of_mem hymem]
      rw [hyeq]
      simp only [Real.log_one, neg_zero, zero_pow hm0, zero_div, Complex.ofReal_zero]
      rw [zhangG, if_neg hlt]
      norm_num
    · rw [Set.indicator_of_notMem hymem]
      rw [zhangG, if_neg hlt]
      norm_num

/-- The r-th Mellin coefficient after the 1/(2π) factor is exactly the paper's
    arithmetic summand, including the case dr ≥ D where both vanish. -/
lemma zhA1Term_kernel_eq {k : ℕ} (h : Fin k → ℕ) {x d r : ℕ}
    (hd : d ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0) :
    (zhangA1Series h d r / (r : ℂ)) *
        zhKernel (zhangK + zhangL0) (((d : ℝ) * (r : ℝ) / zhangD x)) =
      if r.Coprime d then
        (ArithmeticFunction.moebius r : ℂ) * (zhangVarphi1 h r : ℂ) / (r : ℂ) *
          (zhangG x (d * r) : ℂ)
      else 0 := by
  rw [zhKernel_eq_zhangG hx hd hr]
  unfold zhangA1Series
  split_ifs
  · ring
  · simp

/-- Terms beyond ceil(D/d) vanish because the kernel is then zero. -/
lemma zhA1Term_kernel_eq_zero_of_large {k : ℕ} (h : Fin k → ℕ) {x d r : ℕ}
    (hd : d ≠ 0) (hx : x ≠ 0) (_hr : r ≠ 0)
    (hrlarge : Nat.ceil (zhangD x / (d : ℝ)) < r) :
    (zhangA1Series h d r / (r : ℂ)) *
        zhKernel (zhangK + zhangL0) (((d : ℝ) * (r : ℝ) / zhangD x)) = 0 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hDpos : 0 < zhangD x := by
    dsimp [zhangD, zhangVarpi]
    have hxpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx
    positivity
  have hceil_lt : zhangD x / (d : ℝ) < (r : ℝ) := by
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hrlarge)
  have hD_lt : zhangD x < (d : ℝ) * (r : ℝ) := by
    rw [div_lt_iff₀ hdpos] at hceil_lt
    simpa [mul_comm] using hceil_lt
  have hygt : 1 < (d : ℝ) * (r : ℝ) / zhangD x := by
    rw [lt_div_iff₀ hDpos]
    simpa using hD_lt
  rw [zhKernel, Set.indicator_of_notMem]
  · simp
  · intro hymem
    exact (not_lt_of_ge hymem.2) hygt

/-- The infinite Mellin series collapses to the finite paper sum A₁(d). -/
lemma zhA1Tsum_eq_sum {k : ℕ} (h : Fin k → ℕ) (x d : ℕ) (hd : d ≠ 0)
    (hx : x ≠ 0) :
    (∑' r : ℕ, (zhangA1Series h d r / (r : ℂ)) *
        zhKernel (zhangK + zhangL0) (((d : ℝ) * (r : ℝ) / zhangD x))) =
      zhangA1Sum h x d := by
  rw [zhangA1Sum]
  let S : Finset ℕ := Finset.Icc 1 (Nat.ceil (zhangD x / (d : ℝ)))
  change (∑' r : ℕ, (zhangA1Series h d r / (r : ℂ)) *
        zhKernel (zhangK + zhangL0) (((d : ℝ) * (r : ℝ) / zhangD x))) =
      ∑ r ∈ S,
        if r.Coprime d then
          (ArithmeticFunction.moebius r : ℂ) * (zhangVarphi1 h r : ℂ) / (r : ℂ) *
            (zhangG x (d * r) : ℂ)
        else 0
  rw [tsum_eq_sum (s := S)]
  · apply Finset.sum_congr rfl
    intro r hrmem
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrmem).1
    have hr0 : r ≠ 0 := by omega
    exact zhA1Term_kernel_eq h hd hx hr0
  · intro r hrnotmem
    by_cases hr0 : r = 0
    · subst r
      simp [zhangA1Series]
    · have hnotS : ¬ (1 ≤ r ∧ r ≤ Nat.ceil (zhangD x / (d : ℝ))) := by
        simpa [S] using hrnotmem
      have hr1 : 1 ≤ r := Nat.succ_le_iff.mp (Nat.pos_of_ne_zero hr0)
      have hrle_or_gt : r ≤ Nat.ceil (zhangD x / (d : ℝ)) ∨ Nat.ceil (zhangD x / (d : ℝ)) < r :=
        le_or_gt r _
      cases hrle_or_gt with
      | inl hrle =>
          exact False.elim (hnotS ⟨hr1, hrle⟩)
      | inr hrlarge =>
          exact zhA1Term_kernel_eq_zero_of_large h hd hx hr0 hrlarge

/-- After multiplying by 1/(2π), each Fubini term integral is the paper summand. -/
lemma zhScaledFubiniTerm_integral_eq {k : ℕ} (h : Fin k → ℕ) (x d r : ℕ)
    (hd : d ≠ 0) (hx : x ≠ 0) (c : ℝ) (hc : 1 < c) :
    (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, zhFubiniTerm h x d r c t) =
      (zhangA1Series h d r / (r : ℂ)) *
        zhKernel (zhangK + zhangL0) (((d : ℝ) * (r : ℝ) / zhangD x)) := by
  by_cases hr : r = 0
  · subst r
    simp [zhFubiniTerm, zhangA1Series]
  · rw [zhFubiniTerm_integral_eq h x d r hd hx hr c hc]
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by norm_num [Real.pi_pos]
    field_simp [h2pi]

/-- Sum of the scaled term integrals equals the finite arithmetic sum A₁(d). -/
lemma zhIntegralTsum_eq_zhangA1Sum {k : ℕ} (h : Fin k → ℕ) (x d : ℕ)
    (hd : d ≠ 0) (hx : x ≠ 0) (c : ℝ) (hc : 1 < c) :
    (∑' r : ℕ, (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, zhFubiniTerm h x d r c t)) =
      zhangA1Sum h x d := by
  simp_rw [zhScaledFubiniTerm_integral_eq (h := h) (x := x) (d := d)
    (hd := hd) (hx := hx) (c := c) (hc := hc)]
  exact zhA1Tsum_eq_sum h x d hd hx

/-- Stage D, nonzero-x case: the truncated contour tends to A₁(d). -/
lemma zhangLemma2_O3_perron_inversion_v3_of_ne_zero {k : ℕ} (h : Fin k → ℕ)
    (d : ℕ) (hd : d ≠ 0) (x : ℕ) (hx : x ≠ 0) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
      atTop (𝓝 (zhangA1Sum h x d)) := by
  let f : ℝ → ℂ := fun t => zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * I)
  have hint : Integrable f := by
    dsimp [f]
    exact zhIntegrand_integrable h x d hd hx c hc
  have htend : Tendsto (fun T : ℝ => ∫ t in -T..T, f t) atTop (𝓝 (∫ t : ℝ, f t)) :=
    intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot : Tendsto (fun T : ℝ => -T) atTop atBot) tendsto_id
  have hscaled := htend.const_mul (1 / (2 * Real.pi : ℂ))
  have hlim : (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, f t) = zhangA1Sum h x d := by
    dsimp [f]
    calc
      (1 / (2 * Real.pi : ℂ)) *
          (∫ t : ℝ, zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * I)) =
        (1 / (2 * Real.pi : ℂ)) *
          (∑' r : ℕ, ∫ t : ℝ, zhFubiniTerm h x d r c t) := by
            rw [← zhFubini_integral_tsum h x d hd hx c hc]
      _ = ∑' r : ℕ, (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, zhFubiniTerm h x d r c t) := by
            rw [← tsum_mul_left]
      _ = zhangA1Sum h x d := zhIntegralTsum_eq_zhangA1Sum h x d hd hx c hc
  rw [hlim] at hscaled
  simpa [zhangLemma2ContourIntegralFull, f] using hscaled

/-- The sieve parameter vanishes at x = 0. -/
lemma zhangD_zero : zhangD 0 = 0 := by
  dsimp [zhangD, zhangVarpi]
  norm_num only [Nat.cast_zero]

/-- At x = 0 the arithmetic sum is empty. -/
lemma zhangA1Sum_zero_x {k : ℕ} (h : Fin k → ℕ) (d : ℕ) :
    zhangA1Sum h 0 d = 0 := by
  rw [zhangA1Sum, zhangD_zero]
  simp

/-- At x = 0 the Perron integrand vanishes identically. -/
lemma zhangLemma2ContourIntegralFull_zero_x {k : ℕ} (h : Fin k → ℕ)
    (d : ℕ) (c T : ℝ) (hc : 1 < c) :
    zhangLemma2ContourIntegralFull h 0 d c T = 0 := by
  have hfun : (fun t : ℝ => zhangLemma2IntegrandFull h 0 d ((c : ℂ) + (t : ℂ) * I)) =
      (fun _ : ℝ => (0 : ℂ)) := by
    funext t
    unfold zhangLemma2IntegrandFull
    have hsne : ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
      ne_zero_of_one_lt_re (by simp; linarith)
    rw [zhangD_zero]
    simp [hsne]
  simp [zhangLemma2ContourIntegralFull, hfun]

/-- Full corrected v3 O3 theorem, including the degenerate x = 0 case. -/
theorem solution
    (_hO2 : ∀ {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (_hd : d ≠ 0) (s : ℂ), 1 < s.re →
      Tendsto
        (fun y : ℕ =>
          zhangTheta1Local h d s * zhangG1Truncated h y s *
            ((riemannZeta (1 + s)) ^ (-(zhangK : ℤ))))
        atTop
        (𝓝 (LSeries (zhangA1Series h d) (1 + s))))
    {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (hd : d ≠ 0) (x : ℕ) (c : ℝ) (hc : 1 < c) :
    Tendsto (fun T : ℝ => zhangLemma2ContourIntegralFull h x d c T)
      atTop (𝓝 (zhangA1Sum h x d)) := by
  by_cases hx : x = 0
  · subst x
    have hf : (fun T : ℝ => zhangLemma2ContourIntegralFull h 0 d c T) = fun _ => (0 : ℂ) := by
      funext T
      exact zhangLemma2ContourIntegralFull_zero_x h d c T hc
    rw [hf, zhangA1Sum_zero_x h d]
    exact tendsto_const_nhds
  · exact zhangLemma2_O3_perron_inversion_v3_of_ne_zero h d hd x hx c hc
