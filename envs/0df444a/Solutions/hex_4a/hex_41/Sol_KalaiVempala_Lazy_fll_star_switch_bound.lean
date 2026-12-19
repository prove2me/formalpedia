-- Prove2me | solution 1 for KalaiVempala.Lazy.fll_star_switch_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:57:26.030787+00:00
-- url     : https://prove2.me/submissions/95a7f412-9f67-407f-98fb-788627db8732

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_06.hex_0b.Def_KalaiVempala_Lazy_Setting

set_option autoImplicit false
open MeasureTheory OracleRO.ApproxFPL

namespace KalaiVempala.Lazy

lemma sw_acc {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v p : Fin n → ℝ) :
    1 - fllStarAccept ε v p ≤ ε * ∑ i, |v i| := by
  have h1 : ∑ i, |p i - v i| ≤ ∑ i, |p i| + ∑ i, |v i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_sub (p i) (v i)
    linarith
  have hC : 0 ≤ ε * ∑ i, |v i| := by positivity
  set x := ε * (∑ i, |p i - v i| - ∑ i, |p i|) with hx
  have hxC : x ≤ ε * ∑ i, |v i| := by
    rw [hx]; exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  unfold fllStarAccept
  rw [← hx]
  have he := Real.add_one_le_exp (-x)
  rcases le_total 1 (Real.exp (-x)) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma sw_kern_meas {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) :
    Measurable fun p : Fin n → ℝ => ENNReal.ofReal (fllStarAccept ε v p) • Measure.dirac (p, p - v)
    + ENNReal.ofReal (1 - fllStarAccept ε v p) • Measure.dirac (p, -p) := by
  have ha : Measurable (fllStarAccept (n := n) ε v) := by unfold fllStarAccept; fun_prop
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  simp_rw [Measure.dirac_apply' _ hs]
  have hi : Measurable (s.indicator (1 : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal)) :=
    measurable_one.indicator hs
  refine Measurable.add (Measurable.mul (by fun_prop) (hi.comp (by fun_prop)))
    (Measurable.mul (by fun_prop) (hi.comp (by fun_prop)))

theorem main {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ)
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν] :
    fllStarJoint ε v ν {q | q.2 ≠ q.1 - v} ≤ ENNReal.ofReal (ε * ∑ i, |v i|) := by
  have hS : MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 ≠ q.1 - v} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  unfold fllStarJoint
  rw [Measure.bind_apply hS (sw_kern_meas ε v).aemeasurable]
  calc ∫⁻ p, (ENNReal.ofReal (fllStarAccept ε v p) • Measure.dirac (p, p - v)
        + ENNReal.ofReal (1 - fllStarAccept ε v p) • Measure.dirac (p, -p))
          {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 ≠ q.1 - v} ∂ν
      ≤ ∫⁻ _p, ENNReal.ofReal (ε * ∑ i, |v i|) ∂ν := by
        refine lintegral_mono fun p => ?_
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hS]
        have h0 : Set.indicator {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 ≠ q.1 - v} 1 (p, p - v)
            = (0 : ENNReal) := by simp
        rw [h0, mul_zero, zero_add]
        calc ENNReal.ofReal (1 - fllStarAccept ε v p) *
              Set.indicator {q : (Fin n → ℝ) × (Fin n → ℝ) | q.2 ≠ q.1 - v} 1 (p, -p)
            ≤ ENNReal.ofReal (1 - fllStarAccept ε v p) * 1 := by
              gcongr
              exact Set.indicator_le_self' (fun _ _ => zero_le') _ |>.trans (by simp)
          _ ≤ _ := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal (sw_acc ε hε v p)
    _ = ENNReal.ofReal (ε * ∑ i, |v i|) := by simp

end KalaiVempala.Lazy

theorem solution {n : ℕ} (ε : ℝ) (hε : 0 < ε) (v : Fin n → ℝ)
    (ν : MeasureTheory.Measure (Fin n → ℝ)) [MeasureTheory.IsProbabilityMeasure ν] :
    KalaiVempala.Lazy.fllStarJoint ε v ν {q | q.2 ≠ q.1 - v} ≤ ENNReal.ofReal (ε * ∑ i, |v i|) :=
  KalaiVempala.Lazy.main ε hε v ν
