-- Prove2me | solution 1 for RoughSurfaceScattering.besselY0_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T08:25:21.939004+00:00
-- url     : https://prove2.me/submissions/4dc66b8c-5286-4662-8ae5-20dc11656750

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c5.hex_ac.Thm_RoughSurfaceScattering_bessel_poisson_asymptotics

open MeasureTheory Filter Topology
open MeasureTheory Filter Topology Real Finset
open RoughSurfaceScattering



noncomputable def Wl (m : ℕ) : ℝ := ∏ i ∈ range m, (2 * (i : ℝ) + 1) / (2 * i + 2)

lemma Wl_succ (m : ℕ) : Wl (m + 1) = Wl m * ((2 * m + 1) / (2 * m + 2)) := by
  rw [Wl, Wl, prod_range_succ]

lemma int_cos_pow_even (m : ℕ) : ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) = π / 2 * Wl m := by
  induction m with
  | zero => simp [Wl]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_cos_pow, ih, Wl_succ]
    simp
    push_cast
    field_simp
    try ring

lemma integrable_cos_pow_mul_log_sin (n : ℕ) :
    IntervalIntegrable (fun θ => cos θ ^ n * log (sin θ)) volume 0 (π / 2) :=
  (intervalIntegrable_log_sin (a := 0) (b := π / 2)).continuousOn_mul (by fun_prop)

/-- `∫₀^{π/2} cos^{2m} log sin = -(π/2) W_m (log 2 + H_m/2)` -/
lemma int_cos_pow_log_sin (m : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) * log (sin θ) =
      -(π / 2) * Wl m * (log 2 + (harmonic m : ℝ) / 2) := by
  induction m with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, harmonic_zero, Rat.cast_zero, zero_div, add_zero, Wl,
      range_zero, prod_empty, mul_one]
    rw [integral_log_sin_zero_pi_div_two]; ring
  | succ m ih =>
    -- the recursion from `F = cos^{2m+1} · sin · log sin`
    set F : ℝ → ℝ := fun θ => cos θ ^ (2 * m + 1) * (sin θ * log (sin θ))
    set F' : ℝ → ℝ := fun θ => (-(2 * m + 1) * cos θ ^ (2 * m) + (2 * m + 2) * cos θ ^ (2 * m + 2)) *
      log (sin θ) + cos θ ^ (2 * m + 2)
    have hπ : (0 : ℝ) ≤ π / 2 := by positivity
    have hFc : ContinuousOn F (Set.Icc 0 (π / 2)) := by
      have : Continuous fun θ : ℝ => sin θ * log (sin θ) :=
        Real.continuous_mul_log.comp continuous_sin
      exact (by fun_prop : Continuous fun θ : ℝ => cos θ ^ (2 * m + 1)).continuousOn.mul
        this.continuousOn
    have hFd : ∀ θ ∈ Set.Ioo 0 (π / 2), HasDerivAt F (F' θ) θ := by
      intro θ hθ
      have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
      have h1 := (hasDerivAt_cos θ).pow (2 * m + 1)
      have h2 := (hasDerivAt_sin θ).mul ((hasDerivAt_sin θ).log hs.ne')
      have := h1.mul h2
      refine this.congr_deriv ?_
      simp only [F', Pi.mul_apply, Pi.pow_apply]
      have hsc : sin θ ^ 2 = 1 - cos θ ^ 2 := by rw [sin_sq]
      have hcs : cos θ * cos θ ^ (2 * m + 1) = cos θ ^ (2 * m + 2) := by ring
      have hcs2 : cos θ ^ (2 * m + 2) = cos θ ^ (2 * m) * cos θ ^ 2 := by ring
      field_simp
      push_cast
      rw [hcs2]
      have : sin θ * sin θ = 1 - cos θ ^ 2 := by rw [← sq, hsc]
      linear_combination (-(2 * (m : ℝ) + 1) * cos θ ^ (2 * m) * log (sin θ)) * this
    have hF'i : IntervalIntegrable F' volume 0 (π / 2) := by
      have a := integrable_cos_pow_mul_log_sin (2 * m)
      have b := integrable_cos_pow_mul_log_sin (2 * m + 2)
      have c : IntervalIntegrable (fun θ : ℝ => cos θ ^ (2 * m + 2)) volume 0 (π / 2) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have := ((a.const_mul (-(2 * (m : ℝ) + 1))).add (b.const_mul (2 * (m : ℝ) + 2))).add c
      have e : F' = fun θ => -(2 * (m : ℝ) + 1) * (cos θ ^ (2 * m) * log (sin θ)) +
          (2 * (m : ℝ) + 2) * (cos θ ^ (2 * m + 2) * log (sin θ)) + cos θ ^ (2 * m + 2) := by
        funext θ; simp only [F']; ring
      rw [e]; exact this
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ hFc hFd hF'i
    have hFb : F (π / 2) = 0 := by simp [F]
    have hFa : F 0 = 0 := by simp [F]
    rw [hFb, hFa, sub_zero] at hFTC
    have hsplit : ∫ θ in (0 : ℝ)..(π / 2), F' θ =
        -(2 * m + 1) * (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) * log (sin θ)) +
        (2 * m + 2) * (∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m + 2) * log (sin θ)) +
        ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m + 2) := by
      have a := integrable_cos_pow_mul_log_sin (2 * m)
      have b := integrable_cos_pow_mul_log_sin (2 * m + 2)
      have c : IntervalIntegrable (fun θ : ℝ => cos θ ^ (2 * m + 2)) volume 0 (π / 2) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (a.const_mul _) (b.const_mul _),
        ← intervalIntegral.integral_add ((a.const_mul _).add (b.const_mul _)) c]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [F']; ring
    rw [hsplit, ih, show 2 * m + 2 = 2 * (m + 1) by ring, int_cos_pow_even] at hFTC
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hFTC ⊢
    rw [harmonic_succ, Wl_succ]
    push_cast
    have hm : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    rw [Wl_succ] at hFTC
    field_simp at hFTC ⊢
    linear_combination hFTC

lemma Wl_eq (m : ℕ) : Wl m = ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) := by
  induction m with
  | zero => simp [Wl]
  | succ m ih =>
    rw [Wl_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- the Poisson-type integral for `Y₀` -/
noncomputable def PY (x : ℝ) : ℝ :=
  4 / π ^ 2 * ∫ θ in (0 : ℝ)..(π / 2),
    cos (x * cos θ) * (eulerMascheroniConstant + log (2 * x) + 2 * log (sin θ))

theorem besselY0_eq_PY (x : ℝ) (hx : 0 < x) : RoughSurfaceScattering.besselY0 x = PY x := by
  set γ := eulerMascheroniConstant
  set w : ℝ → ℝ := fun θ => γ + log (2 * x) + 2 * log (sin θ)
  have hwi : IntervalIntegrable w volume 0 (π / 2) := by
    have := (intervalIntegrable_log_sin (a := 0) (b := π / 2)).const_mul 2
    exact (intervalIntegrable_const.add this)
  set a : ℕ → ℝ := fun m => (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)
  -- termwise integration
  have hs : Summable fun m : ℕ => |x| ^ (2 * m) / ((2 * m).factorial : ℝ) :=
    (Real.summable_pow_div_factorial |x|).comp_injective (fun a b h => by simpa using h)
  have hsum : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..(π / 2),
      (-1 : ℝ) ^ m * (x * cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ) * w θ)
      (∫ θ in (0 : ℝ)..(π / 2), cos (x * cos θ) * w θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m θ => |x| ^ (2 * m) / ((2 * m).factorial : ℝ) * |w θ|) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
    · exact (hwi.continuousOn_mul (g := fun θ => (-1 : ℝ) ^ m * (x * cos θ) ^ (2 * m) /
        ((2 * m).factorial : ℝ)) (by fun_prop)).def'.aestronglyMeasurable
    · refine ae_of_all _ fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ)), abs_pow]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)
    · exact ae_of_all _ fun θ _ => hs.mul_right _
    · have e : (fun θ => ∑' m : ℕ, |x| ^ (2 * m) / ((2 * m).factorial : ℝ) * |w θ|) =
          fun θ => (∑' m : ℕ, |x| ^ (2 * m) / ((2 * m).factorial : ℝ)) * |w θ| := by
        funext θ; exact tsum_mul_right
      rw [e]; exact hwi.abs.const_mul _
    · exact ae_of_all _ fun θ _ => by
        have := (Real.hasSum_cos (x * cos θ)).mul_right (w θ)
        simpa [mul_comm] using this
  -- evaluation of each term
  have hterm : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(π / 2),
      (-1 : ℝ) ^ m * (x * cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ) * w θ =
      π / 2 * (a m * (γ + log (x / 2) - (harmonic m : ℝ))) := by
    intro m
    have e : (fun θ => (-1 : ℝ) ^ m * (x * cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ) * w θ) =
        fun θ => ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          ((γ + log (2 * x)) * cos θ ^ (2 * m) + 2 * (cos θ ^ (2 * m) * log (sin θ))) := by
      funext θ; simp only [w]; rw [mul_pow]; ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos_pow_even,
      int_cos_pow_log_sin, Wl_eq]
    · have hl : log (x / 2) = log (2 * x) - 2 * log 2 := by
        rw [log_div hx.ne' two_ne_zero, log_mul two_ne_zero hx.ne']; ring
      simp only [a]
      rw [hl, div_pow, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
      have hf : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
      have hm : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (integrable_cos_pow_mul_log_sin (2 * m)).const_mul 2
  simp only [hterm] at hsum
  -- the series for `J₀` and for the harmonic part
  have hJ : HasSum a (RoughSurfaceScattering.besselJ0 x) := by
    have hsa : Summable a := by
      refine Summable.of_norm_bounded (g := fun m : ℕ => (x / 2) ^ (2 * m) / (m.factorial : ℝ))
        ?_ fun m => ?_
      · simpa [pow_mul] using Real.summable_pow_div_factorial ((x / 2) ^ 2)
      · simp only [a, Real.norm_eq_abs]
        rw [abs_div, abs_mul, abs_neg_one_pow, one_mul,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ (x / 2) ^ (2 * m)),
          abs_of_pos (by positivity : (0:ℝ) < (m.factorial : ℝ) ^ 2)]
        have h1 : (1 : ℝ) ≤ m.factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith
    unfold RoughSurfaceScattering.besselJ0
    exact hsa.hasSum
  have hmain := hsum.div_const (π / 2)
  have hpi : π / 2 ≠ 0 := by positivity
  simp only [mul_div_cancel_left₀ _ hpi] at hmain
  have hH : HasSum (fun m => a m * (harmonic m : ℝ))
      ((γ + log (x / 2)) * RoughSurfaceScattering.besselJ0 x -
        (∫ θ in (0 : ℝ)..(π / 2), cos (x * cos θ) * w θ) / (π / 2)) := by
    have := (hJ.mul_left (γ + log (x / 2))).sub hmain
    refine this.congr_fun ?_
    intro m; ring
  have hH1 := (hasSum_nat_add_iff' 1).mpr hH
  simp only [Finset.range_one, Finset.sum_singleton, harmonic_zero, Rat.cast_zero, mul_zero,
    sub_zero] at hH1
  unfold RoughSurfaceScattering.besselY0
  have e2 : (∑' m : ℕ, (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) * (x / 2) ^ (2 * (m + 1)) /
      (((m + 1).factorial : ℝ) ^ 2)) = -∑' m : ℕ, a (m + 1) * (harmonic (m + 1) : ℝ) := by
    rw [← tsum_neg]
    congr 1; funext m; simp only [a]; rw [pow_succ]; ring
  rw [e2, hH1.tsum_eq, hJ.tsum_eq.symm.trans (rfl)]
  simp only [PY]
  rw [show log (x / 2) + γ = γ + log (x / 2) by ring]
  field_simp
  ring


theorem solution :
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * besselY0 x -
        Real.sqrt (2 / Real.pi) * Real.sin (x - Real.pi / 4)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun x : ℝ => Real.sqrt x * deriv besselY0 x -
        Real.sqrt (2 / Real.pi) * Real.cos (x - Real.pi / 4)) Filter.atTop (nhds 0) := by
  obtain ⟨h1, h2⟩ := RoughSurfaceScattering.bessel_poisson_asymptotics
  have hPY : PY = fun y : ℝ => 4 / Real.pi ^ 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos (y * Real.cos θ) * (Real.eulerMascheroniConstant + Real.log (2 * y) +
        2 * Real.log (Real.sin θ)) := rfl
  constructor
  · refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [besselY0_eq_PY x hx, hPY]
  · refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hev : RoughSurfaceScattering.besselY0 =ᶠ[𝓝 x] PY := by
      filter_upwards [lt_mem_nhds hx] with y hy using besselY0_eq_PY y hy
    rw [hev.deriv_eq, hPY]
