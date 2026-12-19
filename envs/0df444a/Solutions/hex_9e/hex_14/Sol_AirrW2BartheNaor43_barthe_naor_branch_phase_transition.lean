-- Prove2me | solution 1 for AirrW2BartheNaor43.barthe_naor_branch_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:58:26.295877+00:00
-- url     : https://prove2.me/submissions/12bee546-81fa-44c9-b651-352f8fd5a474

import Mathlib
import Definitions.hex_5f.hex_bb.Def_AirrW2BartheNaor43
set_option autoImplicit false
open Real Finset MeasureTheory
open AirrW2BartheNaor43
namespace AirrW2BartheNaor43

lemma hd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt hLogRatio (1/x - π * cos (π*x) / sin (π*x) - 2 * Real.log 2) x := by
  have h0 : 0 < x := hx.1
  have hs : 0 < sin (π*x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hx.2, Real.pi_pos])
  have a : HasDerivAt (fun t : ℝ => 2*t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have b : HasDerivAt (fun t : ℝ => sin (π*t)) (cos (π*x) * π) x := by
    simpa using ((hasDerivAt_id x).const_mul π).sin
  have h1 := a.div b hs.ne'
  have h2 := h1.log (by simp only [Pi.div_apply]; positivity)
  have h3 : HasDerivAt (fun t : ℝ => (2*t-1) * Real.log 2) (2 * Real.log 2) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const (Real.log 2)
  have h4 := h2.sub h3
  unfold hLogRatio
  refine h4.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp

lemma hd2 (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    deriv hLogRatio x = 1/x - π * cos (π*x) / sin (π*x) - 2 * Real.log 2 := (hd x hx).deriv

lemma hdd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (deriv hLogRatio) (-(1/x^2) + π^2 / sin (π*x)^2) x := by
  have h0 : 0 < x := hx.1
  have hs : 0 < sin (π*x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hx.2, Real.pi_pos])
  have ev : deriv hLogRatio =ᶠ[nhds x] fun t => 1/t - π * cos (π*t) / sin (π*t) - 2 * Real.log 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using hd2 t ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ ev
  have a : HasDerivAt (fun t : ℝ => 1/t) (-(1/x^2)) x := by
    simpa [one_div] using (hasDerivAt_inv h0.ne')
  have b : HasDerivAt (fun t : ℝ => π * cos (π*t)) (π * (-sin (π*x) * π)) x := by
    simpa using (((hasDerivAt_id x).const_mul π).cos).const_mul π
  have c : HasDerivAt (fun t : ℝ => sin (π*t)) (cos (π*x) * π) x := by
    simpa using ((hasDerivAt_id x).const_mul π).sin
  have e := (a.sub (b.div c hs.ne')).sub_const (2 * Real.log 2)
  refine e.congr_deriv ?_
  have := sin_sq_add_cos_sq (π*x)
  have n : π * (-sin (π*x) * π) * sin (π*x) - π * cos (π*x) * (cos (π*x) * π) = -π^2 := by
    linear_combination (-π^2) * this
  rw [n]; ring

lemma h_strict : StrictConvexOn ℝ (Set.Ioc (0:ℝ) (1/2)) hLogRatio := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioc _ _)
  · intro x hx
    have hs : 0 < sin (π*x) := Real.sin_pos_of_pos_of_lt_pi (by have := hx.1; positivity) (by nlinarith [hx.2, Real.pi_pos, hx.1])
    apply ContinuousAt.continuousWithinAt
    unfold hLogRatio
    have hx0 : 0 < x := hx.1
    fun_prop (disch := first | positivity | exact hs.ne')
  · intro x hx
    rw [interior_Ioc] at hx
    have hx1 : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have : deriv^[2] hLogRatio x = -(1/x^2) + π^2 / sin (π*x)^2 := by
      rw [Function.iterate_succ, Function.iterate_one]
      exact (hdd x hx1).deriv
    rw [this]
    have h0 : 0 < x := hx.1
    have hs : 0 < sin (π*x) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [hx.2, Real.pi_pos])
    have hlt : sin (π*x) < π*x := Real.sin_lt (by positivity)
    have : 1/x^2 < π^2 / sin (π*x)^2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hs h0, mul_pos Real.pi_pos h0]
    linarith

lemma h_quarter : hLogRatio (1/4) = 0 := by
  unfold hLogRatio
  have : π * (1/4:ℝ) = π/4 := by ring
  rw [this, Real.sin_pi_div_four]
  have hs : (0:ℝ) < √2 := by positivity
  have e : 2 * (1/4:ℝ) / (√2/2) = (√2)⁻¹ := by field_simp; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [e, Real.log_inv, Real.log_sqrt (by norm_num)]
  ring

lemma h_half : hLogRatio (1/2) = 0 := by
  unfold hLogRatio
  have : π * (1/2:ℝ) = π/2 := by ring
  rw [this, Real.sin_pi_div_two]
  norm_num

lemma h_pos (t : ℝ) (h0 : 0 < t) (h1 : t < 1/4) : 0 < hLogRatio t := by
  have hb : 0 < (1/4 - t)/(1/2 - t) := div_pos (by linarith) (by linarith)
  have ha : 0 < 1 - (1/4 - t)/(1/2 - t) := by
    have : (1/4 - t)/(1/2 - t) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have key := h_strict.2 (x := t) (y := 1/2) ⟨h0, by linarith⟩ ⟨by norm_num, le_refl _⟩ (by linarith) ha hb (by ring)
  have e : (1 - (1/4 - t)/(1/2 - t)) • t + ((1/4 - t)/(1/2 - t)) • (1/2:ℝ) = 1/4 := by
    have hne : (1/2 - t) ≠ 0 := by linarith
    have hne2 : (1 - t*2) ≠ 0 := by linarith
    simp only [smul_eq_mul]; field_simp; ring
  rw [e, h_quarter, h_half] at key
  simp only [smul_eq_mul, mul_zero, add_zero] at key
  by_contra hh
  push Not at hh
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le hh]

lemma h_neg (t : ℝ) (h0 : 1/4 < t) (h1 : t < 1/2) : hLogRatio t < 0 := by
  have hb : 0 < (t - 1/4)/(1/4) := div_pos (by linarith) (by norm_num)
  have ha : 0 < 1 - (t - 1/4)/(1/4) := by
    have : (t - 1/4)/(1/4) < 1 := by rw [div_lt_one (by norm_num)]; linarith
    linarith
  have key := h_strict.2 (x := 1/4) (y := 1/2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_refl _⟩ (by norm_num) ha hb (by ring)
  have e : (1 - (t - 1/4)/(1/4)) • (1/4:ℝ) + ((t - 1/4)/(1/4)) • (1/2:ℝ) = t := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e, h_quarter, h_half] at key
  simpa using key


lemma cmp (q : ℝ) (hq1 : 1 < q) (hq2 : q < 2) :
    ((diagBranch q < gaussBranch q) ↔ 0 < hLogRatio (1 - 1/q)) ∧
    ((gaussBranch q < diagBranch q) ↔ hLogRatio (1 - 1/q) < 0) := by
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < 1 - 1/q := by
    have : 1/q < 1 := by rw [div_lt_one hq0]; exact hq1
    linarith
  have ht1 : 1 - 1/q < 1/2 := by
    have : 1/2 < 1/q := by rw [div_lt_div_iff₀ (by norm_num) hq0]; linarith
    linarith
  set t := 1 - 1/q with ht
  have hs : 0 < sin (π*t) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hX : 0 < 2*t / sin (π*t) := by positivity
  have hd : diagBranch q = Real.exp ((t - 1/2) * Real.log 2) := by
    unfold diagBranch
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1; rw [ht]; ring
  have hdpos : 0 < diagBranch q := by unfold diagBranch; positivity
  have hsq : diagBranch q ^ 2 = Real.exp ((2*t-1) * Real.log 2) := by
    rw [hd, sq, ← Real.exp_add]; congr 1; ring
  have hg : gaussBranch q = Real.sqrt (2*t / sin (π*t)) := by
    unfold gaussBranch; rw [ht]
  have hh : hLogRatio t = Real.log (2*t / sin (π*t)) - (2*t-1) * Real.log 2 := rfl
  constructor
  · rw [hg, Real.lt_sqrt hdpos.le, hsq, hh, ← Real.lt_log_iff_exp_lt hX]
    constructor <;> intro h <;> linarith
  · rw [hg, Real.sqrt_lt' hdpos, hsq, hh, ← Real.log_lt_iff_lt_exp hX]
    constructor <;> intro h <;> linarith

end AirrW2BartheNaor43

theorem solution :
    (∀ q : ℝ, 1 < q → q < 4 / 3 → AirrW2BartheNaor43.diagBranch q < AirrW2BartheNaor43.gaussBranch q) ∧
    (∀ q : ℝ, 4 / 3 < q → q < 2 → AirrW2BartheNaor43.gaussBranch q < AirrW2BartheNaor43.diagBranch q) := by
  have key : ∀ q : ℝ, 1 < q → 0 < 1 - 1/q := fun q hq => by
    have : 1/q < 1 := by rw [div_lt_one (by linarith)]; exact hq
    linarith
  constructor
  · intro q h1 h2
    have hq0 : 0 < q := by linarith
    refine ((AirrW2BartheNaor43.cmp q h1 (by linarith)).1).2 (AirrW2BartheNaor43.h_pos _ (key q h1) ?_)
    have : 1/q > 3/4 := by rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hq0]; linarith
    linarith
  · intro q h1 h2
    have hq0 : 0 < q := by linarith
    refine ((AirrW2BartheNaor43.cmp q (by linarith) h2).2).2 (AirrW2BartheNaor43.h_neg _ ?_ ?_)
    · have : 1/q < 3/4 := by rw [div_lt_div_iff₀ hq0 (by norm_num)]; linarith
      linarith
    · have : 1/2 < 1/q := by rw [div_lt_div_iff₀ (by norm_num) hq0]; linarith
      linarith
