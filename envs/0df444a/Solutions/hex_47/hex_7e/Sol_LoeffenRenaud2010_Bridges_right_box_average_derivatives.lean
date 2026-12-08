-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_box_average_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:21:17.827464+00:00
-- url     : https://prove2.me/submissions/9bc89c44-0bd5-47d1-ad4b-203b50bde95d

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal Topology Interval
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (hvM : Measurable v)
    (hvI : ∀ a b, IntervalIntegrable v volume a b)
    (hvD : ∀ x > 0, DifferentiableAt ℝ v x)
    (hvL : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∃ L : ℝ≥0, LipschitzOnWith L (deriv v) (Icc a b))
    (e : ℝ) (he : 0 < e) :
    let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
    ∀ x > -e,
      HasDerivAt B ((∫ t in (x+e)..(x+2*e), deriv v t)/e) x ∧
      iteratedDeriv 2 B x = (∫ t in (x+e)..(x+2*e), iteratedDeriv 2 v t)/e := by
  let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
  let G := fun z => ∫ t in (0 : ℝ)..z, v t
  change ∀ x > -e, HasDerivAt B _ x ∧ iteratedDeriv 2 B x = _
  have hB (x : ℝ) : B x = (G (x+2*e)-G (x+e))/e := by
    dsimp [B,G]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hvI 0 (x+e)) (hvI (x+e) (x+2*e))]
    ring
  have hGD (t : ℝ) (ht : 0 < t) : HasDerivAt G (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hvI 0 t)
      hvM.stronglyMeasurable.stronglyMeasurableAtFilter (hvD t ht).continuousAt
  have hBd (x : ℝ) (hx : -e < x) :
      HasDerivAt B ((v (x+2*e)-v (x+e))/e) x := by
    have H₁ : HasDerivAt (fun z => G (z+2*e)) (v (x+2*e)) x := by
      simpa [Function.comp_def] using (hGD (x+2*e) (by linarith)).comp x ((hasDerivAt_id x).add_const (2*e))
    have H₂ : HasDerivAt (fun z => G (z+e)) (v (x+e)) x := by
      simpa [Function.comp_def] using (hGD (x+e) (by linarith)).comp x ((hasDerivAt_id x).add_const e)
    exact ((H₁.sub H₂).div_const e).congr_of_eventuallyEq (Eventually.of_forall hB)
  intro x hx
  have ha : 0 < x+e := by linarith
  have hb : 0 < x+2*e := by linarith
  have hab : x+e ≤ x+2*e := by linarith
  obtain ⟨L,hL⟩ := hvL (x+e) (x+2*e) ha hab
  have hAC : AbsolutelyContinuousOnInterval (deriv v) (x+e) (x+2*e) := by
    exact (show LipschitzOnWith L (deriv v) (uIcc (x+e) (x+2*e)) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hI₁ : (∫ t in (x+e)..(x+2*e), deriv v t) = v (x+2*e)-v (x+e) := by
    apply intervalIntegral.integral_deriv_eq_sub
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact hvD t (ha.trans_le ht.1)
    · apply (hL.continuousOn).intervalIntegrable_of_Icc hab
  refine ⟨hI₁.symm ▸ hBd x hx,?_⟩
  have H₁ : HasDerivAt (fun z => v (z+2*e)) (deriv v (x+2*e)) x := by
    simpa [Function.comp_def] using (hvD _ hb).hasDerivAt.comp x ((hasDerivAt_id x).add_const (2*e))
  have H₂ : HasDerivAt (fun z => v (z+e)) (deriv v (x+e)) x := by
    simpa [Function.comp_def] using (hvD _ ha).hasDerivAt.comp x ((hasDerivAt_id x).add_const e)
  have HB : HasDerivAt (deriv B) ((deriv v (x+2*e)-deriv v (x+e))/e) x :=
    ((H₁.sub H₂).div_const e).congr_of_eventuallyEq
      ((eventually_gt_nhds hx).mono (fun z hz => (hBd z hz).deriv))
  rw [show iteratedDeriv 2 B = deriv (deriv B) by rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one],
      HB.deriv]
  rw [show iteratedDeriv 2 v = deriv (deriv v) by rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] ]
  rw [hAC.integral_deriv_eq_sub]
