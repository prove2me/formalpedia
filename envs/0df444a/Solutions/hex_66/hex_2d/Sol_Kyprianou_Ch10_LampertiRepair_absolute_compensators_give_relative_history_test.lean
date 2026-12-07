-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.absolute_compensators_give_relative_history_test
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:59:51.411471+00:00
-- url     : https://prove2.me/submissions/1ed71644-a4fd-4386-9116-133ecaf9ed5f

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (H : ℝ × Ω → ℝ) (ψ a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (A : Set Ω)
    (hEach : ∀ t : ℝ, Integrable (fun w => H (t,w)) (P.restrict A))
    (hJoint : ∀ s t : ℝ, Integrable H ((volume.restrict (Ioc s t)).prod (P.restrict A)))
    (hTest :
      (∫ w in A, H (b,w) - ψ * (∫ t in (0:ℝ)..b,H (t,w)) ∂P) =
        ∫ w in A, H (a,w) - ψ * (∫ t in (0:ℝ)..a,H (t,w)) ∂P) :
    (∫ w in A, H (b,w) - ψ * (∫ t in a..b,H (t,w)) ∂P) =
      ∫ w in A, H (a,w) ∂P := by
  let Q := P.restrict A
  let J (s t : ℝ) (w : Ω) := ∫ u in s..t,H (u,w)
  have hI (s t : ℝ) (hst : s ≤ t) : Integrable (J s t) Q := by
    simpa only [J,intervalIntegral.integral_of_le hst] using (hJoint s t).integral_prod_right
  have secs (s t : ℝ) (hst : s ≤ t) : ∀ᵐ w ∂Q, IntervalIntegrable (fun u => H (u,w)) volume s t := by
    have H₀ := (integrable_prod_iff (hJoint s t).swap.aestronglyMeasurable).mp (hJoint s t).swap
    filter_upwards [H₀.1] with w hw
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hw
  have Hsum : J 0 b =ᵐ[Q] fun w => J 0 a w + J a b w := by
    filter_upwards [secs 0 a ha,secs a b hab] with w hw hw'
    exact (intervalIntegral.integral_add_adjacent_intervals hw hw').symm
  have Hv : (fun w => H (b,w) - ψ * J a b w) =ᵐ[Q] fun w =>
      (H (b,w) - ψ * J 0 b w) + ψ * J 0 a w := by
    filter_upwards [Hsum] with w hw
    change J 0 b w = _ at hw
    rw [hw]
    ring
  change (∫ w, H (b,w) - ψ * J a b w ∂Q) = ∫ w,H (a,w) ∂Q
  change (∫ w,H (b,w) - ψ * J 0 b w ∂Q) = ∫ w,H (a,w) - ψ * J 0 a w ∂Q at hTest
  rw [integral_congr_ae Hv,
      integral_add (μ := Q) (f := fun w => H (b,w) - ψ * J 0 b w) (g := fun w => ψ * J 0 a w) ((hEach b).sub ((hI 0 b (ha.trans hab)).const_mul ψ)) ((hI 0 a ha).const_mul ψ),
      hTest,integral_sub (μ := Q) (f := fun w => H (a,w)) (g := fun w => ψ * J 0 a w) (hEach a) ((hI 0 a ha).const_mul ψ),sub_add_cancel]
