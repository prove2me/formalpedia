-- Prove2me | solution 1 for BLTCounting.AccuracySpace.claim_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:34.600882+00:00
-- url     : https://prove2.me/submissions/0b3d32ff-03ec-4d94-9b2c-6b4bdfdac110

import Mathlib
import Definitions.hex_ac.hex_8f.Def_BLTCounting_AccuracySpace_FourierKernel
import Theorems.hex_49.hex_ca.Thm_BLTCounting_AccuracySpace_equation_20

open Complex Filter Asymptotics MeasureTheory
open scoped FourierTransform

namespace BLTCounting.AccuracySpace.Claim38

lemma c0_nonneg (y : ℝ) : 0 ≤ c0 y := by
  unfold c0
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma c0_continuous : Continuous c0 := by
  unfold c0
  refine continuous_const.mul (Real.continuous_sqrt.comp ?_)
  refine Continuous.div continuous_const (Real.continuous_cosh.comp (continuous_id.div_const 2)) ?_
  intro x; exact (Real.cosh_pos _).ne'

lemma inv_cosh_le (y : ℝ) : 1 / Real.cosh (y / 2) ≤ 2 * Real.exp (-|y| / 2) := by
  have hc : Real.exp (|y| / 2) / 2 ≤ Real.cosh (y / 2) := by
    rw [← Real.cosh_abs, abs_div, abs_two, Real.cosh_eq]
    have := Real.exp_pos (-(|y| / 2))
    linarith
  have hpos : 0 < Real.exp (|y| / 2) / 2 := by positivity
  calc 1 / Real.cosh (y / 2) ≤ 1 / (Real.exp (|y| / 2) / 2) :=
        one_div_le_one_div_of_le hpos hc
    _ = 2 * Real.exp (-|y| / 2) := by
        rw [neg_div, Real.exp_neg]; field_simp

lemma c0_le_exp (y : ℝ) :
    c0 y ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt 2 * Real.exp (-|y| / 4) := by
  unfold c0
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))
  have h1 : Real.sqrt (1 / Real.cosh (y / 2)) ≤ Real.sqrt (2 * Real.exp (-|y| / 2)) :=
    Real.sqrt_le_sqrt (inv_cosh_le y)
  have h2 : Real.sqrt (2 * Real.exp (-|y| / 2)) = Real.sqrt 2 * Real.exp (-|y| / 4) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  linarith

lemma exp_neg_le (a : ℝ) (ha : 0 < a) : Real.exp (-a) ≤ 2 / a ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg ha.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos a) (by positivity)]
  nlinarith

/-- explicit decay of `c0 (h x)` for `|x| ≥ 1`. -/
lemma c0_scaled_le (h : ℝ) (hh : 0 < h) (x : ℝ) (hx : 1 ≤ |x|) :
    c0 (h * x) ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt 2 * 32 / h ^ 2) * |x| ^ (-(2 : ℝ)) := by
  have hxpos : 0 < |x| := by linarith
  have h1 := c0_le_exp (h * x)
  have ha : 0 < |h * x| / 4 := by rw [abs_mul, abs_of_pos hh]; positivity
  have h2 := exp_neg_le _ ha
  have e : -|h * x| / 4 = -(|h * x| / 4) := by ring
  rw [e] at h1
  have hk : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt 2 := by positivity
  have h3 : c0 (h * x) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt 2 * (2 / (|h * x| / 4) ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  refine h3.trans (le_of_eq ?_)
  rw [Real.rpow_neg hxpos.le, abs_mul, abs_of_pos hh]
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

lemma c0Hat_neg (ω : ℝ) : c0Hat (-ω) = (starRingEnd ℂ) (c0Hat ω) := by
  unfold c0Hat
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]

lemma c0Hat_decay : ∃ K W : ℝ, 0 < W ∧ ∀ ω : ℝ, W ≤ |ω| → ‖c0Hat ω‖ ≤ K / ω ^ 2 := by
  obtain ⟨C, W, hC, hW, hb⟩ := equation_20
  refine ⟨(1 + C / W) * 4 * W ^ (-(1 / 2 : ℝ)) / Real.pi ^ 2, W, hW, ?_⟩
  have key : ∀ ω : ℝ, W ≤ ω →
      ‖c0Hat ω‖ ≤ (1 + C / W) * 4 * W ^ (-(1 / 2 : ℝ)) / Real.pi ^ 2 / ω ^ 2 := by
    intro ω hω
    have hωpos : 0 < ω := lt_of_lt_of_le hW hω
    set B : ℝ := 2 * ω ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi * ω)) with hB
    have hB0 : 0 ≤ B := by positivity
    have h1 : ‖c0Hat ω‖ ≤ (1 + C / ω) * B := by
      have := hb ω hω
      have h2 : ‖c0Hat ω‖ ≤ ‖c0Hat ω - (B : ℂ)‖ + ‖(B : ℂ)‖ := by
        have := norm_add_le (c0Hat ω - (B : ℂ)) (B : ℂ)
        simpa using this
      rw [Complex.norm_real, Real.norm_of_nonneg hB0] at h2
      nlinarith
    have hCω : 1 + C / ω ≤ 1 + C / W := by
      have : C / ω ≤ C / W := div_le_div_of_nonneg_left hC.le hW hω
      linarith
    have hr : ω ^ (-(1 / 2 : ℝ)) ≤ W ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hW hω (by norm_num)
    have he : Real.exp (-(Real.pi * ω)) ≤ 2 / (Real.pi * ω) ^ 2 :=
      exp_neg_le _ (by positivity)
    have hB1 : B ≤ 2 * W ^ (-(1 / 2 : ℝ)) * (2 / (Real.pi * ω) ^ 2) := by
      rw [hB]
      have : 0 ≤ ω ^ (-(1 / 2 : ℝ)) := by positivity
      have : 0 ≤ W ^ (-(1 / 2 : ℝ)) := by positivity
      have : 0 ≤ Real.exp (-(Real.pi * ω)) := (Real.exp_pos _).le
      have : 0 ≤ 2 / (Real.pi * ω) ^ 2 := by positivity
      gcongr
    have hpos : 0 ≤ 1 + C / W := by positivity
    calc ‖c0Hat ω‖ ≤ (1 + C / ω) * B := h1
      _ ≤ (1 + C / W) * (2 * W ^ (-(1 / 2 : ℝ)) * (2 / (Real.pi * ω) ^ 2)) := by
          apply mul_le_mul hCω hB1 hB0 hpos
      _ = (1 + C / W) * 4 * W ^ (-(1 / 2 : ℝ)) / Real.pi ^ 2 / ω ^ 2 := by
          have : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
  intro ω hω
  rcases le_or_gt 0 ω with h0 | h0
  · rw [abs_of_nonneg h0] at hω; exact key ω hω
  · rw [abs_of_neg h0] at hω
    have := key (-ω) hω
    rw [c0Hat_neg, Complex.norm_conj, neg_sq] at this
    exact this

end BLTCounting.AccuracySpace.Claim38

open BLTCounting.AccuracySpace BLTCounting.AccuracySpace.Claim38

theorem solution (h θ : ℝ) (hh : 0 < h) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    Summable (fun t : ℤ => ((c0 (h * t) : ℝ) : ℂ) * cexp (-(I * t * θ))) ∧
      HasSum (fun p : ℤ => ((1 / h : ℝ) : ℂ) * c0Hat ((θ + 2 * Real.pi * p) / h))
        (sampledSymbol h θ) := by
  set g : ℝ → ℂ := fun x => ((c0 (h * x) : ℝ) : ℂ) * cexp (-(I * x * θ)) with hgdef
  have hgc : Continuous g := by
    refine (Complex.continuous_ofReal.comp (c0_continuous.comp
      (continuous_const.mul continuous_id))).mul ?_
    fun_prop
  have hgO : g =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
    refine IsBigO.of_bound ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt 2 * 32 / h ^ 2) ?_
    have hm : (Metric.closedBall (0 : ℝ) 1)ᶜ ∈ Filter.cocompact ℝ :=
      (isCompact_closedBall 0 1).compl_mem_cocompact
    filter_upwards [hm] with x hx
    have hx1 : 1 ≤ |x| := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        not_le] at hx
      exact hx.le
    have hnorm : ‖g x‖ = c0 (h * x) := by
      simp only [hgdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (c0_nonneg _)]
      rw [Complex.norm_exp]
      simp
    rw [hnorm, Real.norm_of_nonneg (by positivity)]
    exact c0_scaled_le h hh x hx1
  -- Fourier transform of g at integers
  have hF : ∀ p : ℤ, 𝓕 g p = ((1 / h : ℝ) : ℂ) * c0Hat ((θ + 2 * Real.pi * p) / h) := by
    intro p
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold c0Hat
    set ω : ℝ := (θ + 2 * Real.pi * p) / h with hω
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ => ((c0 y : ℝ) : ℂ) * cexp (-(I * ω * y))) h
    rw [abs_of_pos (inv_pos.2 hh)] at hsub
    have : ((1 / h : ℝ) : ℂ) * ∫ y : ℝ, ((c0 y : ℝ) : ℂ) * cexp (-(I * ω * y)) =
        ∫ x : ℝ, ((c0 (h * x) : ℝ) : ℂ) * cexp (-(I * ω * ↑(h * x))) := by
      rw [hsub, Complex.real_smul, one_div]
    rw [this]
    congr 1
    funext v
    simp only [hgdef, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    rw [hω]
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
    ring
  -- summability of the Fourier side
  have hsumF : Summable (fun p : ℤ => ((1 / h : ℝ) : ℂ) * c0Hat ((θ + 2 * Real.pi * p) / h)) := by
    obtain ⟨K, W, hW, hK⟩ := c0Hat_decay
    have hK0 : 0 ≤ K := by
      have := hK W (by rw [abs_of_pos hW])
      have h2 : 0 ≤ K / W ^ 2 := le_trans (norm_nonneg _) this
      have : 0 < W ^ 2 := by positivity
      exact (div_nonneg_iff.1 h2).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 this))
    obtain ⟨θl, θu⟩ := hθ
    set N : ℕ := ⌈W * h / Real.pi⌉₊ + 1 with hN
    have hNW : W * h / Real.pi ≤ (N : ℝ) - 1 := by
      rw [hN]; push_cast; simp only [add_sub_cancel_right]; exact Nat.le_ceil _
    have hbound : ∀ p : ℤ, (N : ℝ) ≤ |(p : ℝ)| →
        ‖((1 / h : ℝ) : ℂ) * c0Hat ((θ + 2 * Real.pi * p) / h)‖ ≤
          (1 / h * K * h ^ 2 / Real.pi ^ 2) * |(p : ℝ)| ^ (-(2 : ℝ)) := by
      intro p hp
      have hp1 : 1 ≤ |(p : ℝ)| := by
        have : (1 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈W * h / Real.pi⌉₊]
        linarith
      have hpi := Real.pi_pos
      have habs : Real.pi * |(p : ℝ)| ≤ |θ + 2 * Real.pi * p| := by
        have h1 : |2 * Real.pi * (p : ℝ)| ≤ |θ + 2 * Real.pi * p| + |θ| := by
          have := abs_sub (θ + 2 * Real.pi * p) θ
          simpa using this
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
        have : |θ| ≤ Real.pi := abs_le.2 ⟨θl, θu⟩
        nlinarith
      have hωabs : Real.pi * |(p : ℝ)| / h ≤ |(θ + 2 * Real.pi * p) / h| := by
        rw [abs_div, abs_of_pos hh]
        exact div_le_div_of_nonneg_right habs hh.le
      have hWle : W ≤ Real.pi * |(p : ℝ)| / h := by
        rw [le_div_iff₀ hh]
        have : W * h / Real.pi ≤ |(p : ℝ)| := by linarith
        rw [div_le_iff₀ hpi] at this
        linarith
      have hdec := hK _ (le_trans hWle hωabs)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsq : (Real.pi * |(p : ℝ)| / h) ^ 2 ≤ ((θ + 2 * Real.pi * p) / h) ^ 2 := by
        rw [← sq_abs ((θ + 2 * Real.pi * p) / h)]
        exact pow_le_pow_left₀ (by positivity) hωabs 2
      have hpos : 0 < (Real.pi * |(p : ℝ)| / h) ^ 2 := by positivity
      have h3 : K / ((θ + 2 * Real.pi * p) / h) ^ 2 ≤ K / (Real.pi * |(p : ℝ)| / h) ^ 2 :=
        div_le_div_of_nonneg_left hK0 hpos hsq
      have hppos : 0 < |(p : ℝ)| := by linarith
      have e : K / (Real.pi * |(p : ℝ)| / h) ^ 2 = K * h ^ 2 / Real.pi ^ 2 * |(p : ℝ)| ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hppos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      calc 1 / h * ‖c0Hat ((θ + 2 * Real.pi * p) / h)‖
          ≤ 1 / h * (K / (Real.pi * |(p : ℝ)| / h) ^ 2) := by
            gcongr; exact hdec.trans h3
        _ = (1 / h * K * h ^ 2 / Real.pi ^ 2) * |(p : ℝ)| ^ (-(2 : ℝ)) := by
            rw [e]; ring
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_abs_int_rpow (b := 2) (by norm_num)).mul_left (1 / h * K * h ^ 2 / Real.pi ^ 2)) ?_
    rw [Int.cofinite_eq, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_le_atBot (-(N : ℤ))] with p hp
      apply hbound
      have : (p : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hp
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N, show (0:ℝ) < N by positivity])]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (N : ℤ)] with p hp
      apply hbound
      have : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])]
      exact this
  have hsumF' : Summable (fun n : ℤ => 𝓕 g n) := by
    simp_rw [hF]; exact hsumF
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hgc (b := 2) (by norm_num)
    hgO hsumF' 0
  have hsumL : Summable (fun n : ℤ => g n) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (b := 2) (by norm_num))
      (hgO.comp_tendsto Int.tendsto_coe_cofinite)
  refine ⟨?_, ?_⟩
  · convert hsumL using 1
    funext t
    simp [hgdef]
  · have e1 : sampledSymbol h θ = ∑' n : ℤ, g (0 + n) := by
      unfold sampledSymbol
      congr 1; funext t; simp [hgdef]
    have e2 : ∑' n : ℤ, 𝓕 g n * fourier n ((0 : ℝ) : UnitAddCircle) = ∑' n : ℤ, 𝓕 g n := by
      congr 1; funext n
      rw [QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one]
    rw [e1, hpois, e2]
    simp_rw [hF]
    exact hsumF.hasSum
