-- Prove2me | solution 1 for Kyprianou.Ch05.creepingLimitFromSmallWindowAveragesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:39:28.055986+00:00
-- url     : https://prove2.me/submissions/4704a34d-034a-48fa-a30d-b8ee466ec1a5

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false
/-- The Markov sandwich controls oscillations on arbitrarily short windows. -/
theorem solution
    (p : Real → Real) (c : Real)
    (hBound : ∀ x : Real, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hMarkov : ∀ x s : Real, 0 < x → 0 < s →
      p x * p s ≤ p (x+s) ∧ p (x+s) ≤ p x * p s + 1-p s)
    (hNear : ∀ e : Real, 0 < e → ∃ r : Real, 0 < r ∧
      ∀ s ∈ Ioc (0 : Real) r, 1-e < p s)
    (hInt : ∀ x r : Real, 0 < x → 0 < r → IntervalIntegrable p volume x (x+r))
    (hAvg : ∀ r : Real, 0 < r →
      Tendsto (fun x : Real => (∫ t in x..(x+r), p t)/r) atTop (nhds c)) :
    Tendsto p atTop (nhds c) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he2 : 0 < e/2 := half_pos he
  obtain ⟨r,hr,hn⟩ := hNear (e/2) he2
  filter_upwards [eventually_gt_atTop (0 : Real),
    Metric.tendsto_nhds.mp (hAvg r hr) (e/2) he2] with x hx havg
  have hpoint (t : Real) (ht : t ∈ Icc x (x+r)) :
      p x-e/2 ≤ p t ∧ p t ≤ p x+e/2 := by
    by_cases htx : t = x
    · subst t
      constructor <;> linarith
    have hs : 0 < t-x := sub_pos.mpr (lt_of_le_of_ne ht.1 (Ne.symm htx))
    have hsmall := hn (t-x) ⟨hs, by linarith [ht.2]⟩
    have hm := hMarkov x (t-x) hx hs
    rw [show x+(t-x) = t by ring] at hm
    have hb := hBound x hx
    have hbs := hBound (t-x) hs
    have h1 := mul_nonneg hb.1 (sub_nonneg.mpr hsmall.le)
    have h2 := mul_nonneg (sub_nonneg.mpr hb.2) he2.le
    have h3 := mul_nonneg hb.1 (sub_nonneg.mpr hbs.2)
    constructor <;> nlinarith [hm.1,hm.2]
  have hle : x ≤ x+r := by linarith
  have hL := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := p x-e/2)) (hInt x r hx hr)
    (fun t ht => (hpoint t ht).1)
  have hU := intervalIntegral.integral_mono_on hle
    (hInt x r hx hr) (intervalIntegrable_const (c := p x+e/2))
    (fun t ht => (hpoint t ht).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    show x+r-x = r by ring] at hL hU
  have hL' := (le_div_iff₀ hr).2 (by simpa [mul_comm] using hL)
  have hU' := (div_le_iff₀ hr).2 (by simpa [mul_comm] using hU)
  rw [Real.dist_eq] at havg ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp havg).1],
    by linarith [(abs_lt.mp havg).2]⟩
