-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveScalePrimitiveContinuousV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:16:05.761984+00:00
-- url     : https://prove2.me/submissions/240a3788-f84e-493c-89b3-66a1d313f310

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Lattice

open MeasureTheory Set

set_option autoImplicit false

theorem solution (F : ℝ → ℝ)
    (hF : ContinuousOn F (Ici 0)) (hF0 : ∀ x, 0 ≤ x → 0 ≤ F x)
    (d θ : ℝ) (hd : 0 ≤ d) (hθ : 0 ≤ θ) :
    let U := fun x : ℝ => d * (F x + θ * ∫ y in (0 : ℝ)..x, F y)
    ContinuousOn U (Ici 0) ∧ (∀ x, 0 ≤ x → 0 ≤ U x) := by
  dsimp only
  let Fc := fun x : ℝ => F (max x 0)
  have hFc : Continuous Fc := by
    apply continuousOn_univ.mp
    exact hF.comp ((continuous_id.max continuous_const).continuousOn)
      (fun x _ => le_max_right x 0)
  have hPc : Continuous (fun x => ∫ y in (0 : ℝ)..x, Fc y) :=
    intervalIntegral.continuous_primitive (fun a b => hFc.intervalIntegrable _ _) 0
  have hEq (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      (∫ y in (0 : ℝ)..x, Fc y) = ∫ y in (0 : ℝ)..x, F y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (show 0 ≤ x from hx)] at hy
    dsimp [Fc]
    rw [max_eq_left hy.1]
  have hP : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, F y) (Ici 0) :=
    hPc.continuousOn.congr (fun x hx => (hEq x hx).symm)
  refine ⟨continuousOn_const.mul (hF.add (continuousOn_const.mul hP)), ?_⟩
  intro x hx
  apply mul_nonneg hd (add_nonneg (hF0 x hx) (mul_nonneg hθ ?_))
  exact intervalIntegral.integral_nonneg hx (fun y hy => hF0 y hy.1)
