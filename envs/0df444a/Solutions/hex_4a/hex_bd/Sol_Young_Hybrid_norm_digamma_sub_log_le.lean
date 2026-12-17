-- Prove2me | solution 1 for Young.Hybrid.norm_digamma_sub_log_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:04.197164+00:00
-- url     : https://prove2.me/submissions/cce682d1-a526-456a-b079-e5d222cd36a1

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_2e.hex_95.Thm_Young_Hybrid_log_add_one_sub_log
import Theorems.hex_0e.hex_4f.Thm_Young_Hybrid_sum_inv_sq_le
import Theorems.hex_37.hex_d3.Thm_Young_Hybrid_tendsto_digamma
import Mathlib

/-!
# Gauss's limit for the digamma function (Theorem 1.5, stage A1)

Mathlib has Euler's limit `GammaSeq s n → Γ(s)` pointwise. On a vertical strip `a ≤ Re s ≤ b`
with `a > 0` the convergence is uniform, because the error is bounded by the real integral
`∫ |1_{x ≤ n}(1 - x/n)^n - e^{-x}| (x^{a-1} + x^{b-1}) dx` (`norm_GammaSeq_sub_Gamma_le`).
So the derivatives converge too (Weierstrass), and taking logarithmic derivatives gives

* `tendsto_digamma`: `log n - ∑_{j ≤ n} 1/(s + j) → ψ(s)` for `Re s > 0`.
-/

open Filter Topology MeasureTheory Set

namespace Young.Hybrid




































/-! ### The asymptotics `ψ(z) = log z - 1/(2z) + O(|z|⁻²)` -/

theorem norm_le_norm_add_ofReal {w : ℂ} (hw : 0 ≤ w.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖w‖ ≤ ‖w + t‖ := by
  have h : ‖w‖ ^ 2 ≤ ‖w + t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem add_ofReal_ne_zero {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) : w + t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith



theorem norm_trap_err_le {w : ℂ} (hw : 0 < w.re) :
    ‖∫ t in (0 : ℝ)..1, ((t : ℂ) * (1 - t)) / (w * (w + 1) * (w + t))‖ ≤ 1 / (6 * ‖w‖ ^ 3) := by
  have hw0 : w ≠ 0 := by simpa using add_ofReal_ne_zero hw le_rfl
  have hR : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖((t : ℂ) * (1 - t)) / (w * (w + 1) * (w + t))‖ ≤ (t - t ^ 2) / ‖w‖ ^ 3 := by
    intro t ht
    have h1 : ‖w‖ ≤ ‖w + 1‖ := by simpa using norm_le_norm_add_ofReal hw.le zero_le_one
    have h2 : ‖w‖ ≤ ‖w + t‖ := norm_le_norm_add_ofReal hw.le ht.1.le
    have hnum : ‖(t : ℂ) * (1 - t)‖ = t - t ^ 2 := by
      rw [show (t : ℂ) * (1 - t) = ((t * (1 - t) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1.le (by linarith [ht.2]))]
      ring
    rw [norm_div, hnum, norm_mul, norm_mul]
    apply div_le_div_of_nonneg_left (by nlinarith [ht.2, ht.1]) (by positivity)
    calc ‖w‖ ^ 3 = ‖w‖ * ‖w‖ * ‖w‖ := by ring
      _ ≤ ‖w‖ * ‖w + 1‖ * ‖w + t‖ := by gcongr
  calc _ ≤ ∫ t in (0 : ℝ)..1, (t - t ^ 2) / ‖w‖ ^ 3 :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun t ht ↦ hb t ht)
          ((by fun_prop : Continuous fun t : ℝ ↦ (t - t ^ 2) / ‖w‖ ^ 3).intervalIntegrable _ _)
    _ = 1 / (6 * ‖w‖ ^ 3) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (f := fun x : ℝ ↦ x)
          (g := fun x : ℝ ↦ x ^ 2)
          (continuous_id.intervalIntegrable _ _) ((continuous_pow 2).intervalIntegrable _ _),
          integral_id, integral_pow]
        field_simp
        ring



theorem norm_trapErr_le {w : ℂ} (hw : 0 < w.re) : ‖trapErr w‖ ≤ 1 / (6 * ‖w‖ ^ 3) := by
  unfold trapErr
  rw [log_add_one_sub_log hw, sub_sub_cancel_left, norm_neg]
  exact norm_trap_err_le hw

theorem sum_trapErr (z : ℂ) (hz : 0 < z.re) (n : ℕ) :
    ∑ j ∈ Finset.range n, trapErr (z + j) =
      Complex.log (z + n) - Complex.log z - ∑ j ∈ Finset.range (n + 1), 1 / (z + j) +
        (1 / z + 1 / (z + n)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
    unfold trapErr
    push_cast
    ring_nf



theorem sum_norm_inv_cube_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (6 * ‖z + j‖ ^ 3) ≤ (1 / ‖z‖ ^ 3 + 1 / ‖z‖ ^ 2) / 3 := by
  have hz0 : z ≠ 0 := by simpa using add_ofReal_ne_zero hz le_rfl
  set R := ‖z‖ with hRdef
  have hR : 0 < R := norm_pos_iff.mpr hz0
  have hj : ∀ j : ℕ, 1 / (6 * ‖z + j‖ ^ 3) ≤ 1 / (3 * R) * (1 / (R + j) ^ 2) := by
    intro j
    have h1 : R ≤ ‖z + j‖ := norm_le_norm_add_ofReal hz.le (Nat.cast_nonneg j)
    have h2 : (R + j) ^ 2 ≤ 2 * ‖z + j‖ ^ 2 := by
      have : ‖z + j‖ ^ 2 = R ^ 2 + 2 * z.re * j + (j : ℝ) ^ 2 := by
        rw [hRdef, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
          add_zero]
        ring
      nlinarith [sq_nonneg (R - j), Nat.cast_nonneg (α := ℝ) j]
    have hzj : 0 < ‖z + j‖ := hR.trans_le h1
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      one_mul]
    calc 3 * R * (R + j) ^ 2 ≤ 3 * R * (2 * ‖z + j‖ ^ 2) := by gcongr
      _ ≤ 6 * ‖z + j‖ ^ 3 := by nlinarith [pow_pos hzj 2]
  calc ∑ j ∈ Finset.range n, 1 / (6 * ‖z + j‖ ^ 3)
      ≤ ∑ j ∈ Finset.range n, 1 / (3 * R) * (1 / (R + j) ^ 2) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = 1 / (3 * R) * ∑ j ∈ Finset.range n, 1 / (R + j) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 1 / (3 * R) * (1 / R ^ 2 + 1 / R) := by gcongr; exact sum_inv_sq_le hR n
    _ = (1 / R ^ 3 + 1 / R ^ 2) / 3 := by field_simp




/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/



















/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

/-- **Stirling for the digamma function**: `|ψ(z) - log z + 1/(2z)| ≤ (|z|⁻³ + |z|⁻²)/3` for
`Re z > 0`. -/
theorem solution {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.digamma z - Complex.log z + 1 / (2 * z)‖ ≤ (1 / ‖z‖ ^ 3 + 1 / ‖z‖ ^ 2) / 3 := by
  have hz0 : z ≠ 0 := by simpa using add_ofReal_ne_zero hz le_rfl
  -- `log (z + n) - log n → 0`
  have hlog : Tendsto (fun n : ℕ ↦ Complex.log (z + n) - Complex.log n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Complex.log (1 + z / n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ 1 + z / (n : ℂ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat z).const_add 1
      have h2 := ((continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto).comp this
      simpa [Function.comp_def] using h2
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1z : 1 + z / n ≠ 0 := by
      intro h
      have : z + n = 0 := by
        have := congrArg (· * (n : ℂ)) h
        simp only [zero_mul, add_mul, one_mul] at this
        rw [div_mul_cancel₀ _ (by exact_mod_cast hn)] at this
        linear_combination this
      exact add_ofReal_ne_zero hz (Nat.cast_nonneg n) (by exact_mod_cast this)
    have e : z + (n : ℂ) = ((n : ℝ) : ℂ) * (1 + z / n) := by
      push_cast; field_simp; ring
    show Complex.log (1 + z / n) = Complex.log (z + n) - Complex.log n
    rw [e, Complex.log_ofReal_mul hn' h1z, Complex.ofReal_log hn'.le, Complex.ofReal_natCast]
    ring
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (z + n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun n hpos ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat 1)
    have hre : (n : ℝ) ≤ ‖z + n‖ := by
      have : (n : ℝ) ≤ (z + n).re := by simp; linarith
      exact this.trans (Complex.re_le_norm _)
    have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [norm_div, norm_one]
    exact div_le_div_of_nonneg_left zero_le_one hn hre
  -- the partial sums of the trapezoid errors converge to the error term
  have hS : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, trapErr (z + j)) atTop
      (𝓝 (Complex.digamma z - Complex.log z + 1 / (2 * z))) := by
    have h := (((tendsto_digamma hz).add hlog).sub_const (Complex.log z)).add
      ((hinv.const_add (1 / z)).div_const 2)
    have e : Complex.digamma z + 0 - Complex.log z + (1 / z + 0) / 2 =
        Complex.digamma z - Complex.log z + 1 / (2 * z) := by field_simp; ring
    rw [e] at h
    refine h.congr fun n ↦ ?_
    rw [sum_trapErr z hz n]
    ring
  refine le_of_tendsto (hS.norm) (Filter.Eventually.of_forall fun n ↦ ?_)
  calc ‖∑ j ∈ Finset.range n, trapErr (z + j)‖ ≤ ∑ j ∈ Finset.range n, ‖trapErr (z + j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, 1 / (6 * ‖z + j‖ ^ 3) := Finset.sum_le_sum fun j _ ↦
        norm_trapErr_le (by simp; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    _ ≤ _ := sum_norm_inv_cube_le hz n
