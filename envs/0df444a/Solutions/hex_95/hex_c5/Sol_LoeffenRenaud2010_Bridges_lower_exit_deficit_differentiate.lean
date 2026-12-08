-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.lower_exit_deficit_differentiate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:49:16.293436+00:00
-- url     : https://prove2.me/submissions/b66c6171-c686-4416-a315-3305781b2cc5

import Theorems.hex_00.hex_e2.Thm_LoeffenRenaud2010_Bridges_esscher_exit_deficit_right_derivative
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

private theorem identify (A B : ℝ → ℝ) (a b φ : ℝ) (hφ : 0 < φ)
    (hEq : ∀ t : ℝ, 0 ≤ t → t < φ → A t = B t)
    (hA : HasDerivWithinAt A a (Ici 0) 0)
    (hB : HasDerivWithinAt B b (Ici 0) 0) : a = b := by
  have H : A =ᶠ[𝓝[Ici (0 : ℝ)] 0] B := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hφ)]
      with t ht htφ using hEq t ht htφ
  have HA : HasDerivWithinAt B a (Ici 0) 0 :=
    hA.congr_of_eventuallyEq H.symm (hEq 0 le_rfl hφ).symm
  exact (HA.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans (hB.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem solution (A ψ W : ℝ → ℝ) (x q φ μ deficit : ℝ)
    (hx : 0 ≤ x) (hφ : 0 < φ) (hψ0 : ψ 0 = 0)
    (hψ : HasDerivWithinAt ψ μ (Ici 0) 0)
    (hW : IntervalIntegrable W volume 0 x)
    (hWy : IntervalIntegrable (fun y : ℝ => y * W y) volume 0 x)
    (hWindow : HasDerivWithinAt
      (fun θ : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (θ*(-y))*W y)
      (∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0)
    (hA : HasDerivWithinAt A deficit (Ici 0) 0)
    (hStrip : ∀ θ : ℝ, 0 ≤ θ → θ < φ →
      A θ =
        Real.exp (θ*x) * (1 + (q-ψ θ) * ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y) -
        (q-ψ θ)/(φ-θ)*W x) :
    deficit =
      x - μ * (∫ y in (0 : ℝ)..x, W y) +
        q * (∫ y in (0 : ℝ)..x, (x-y)*W y) - (q-φ*μ)/φ^2*W x := by
  let G (θ : ℝ) := ∫ y in (0 : ℝ)..x, Real.exp (θ*(-y))*W y
  let J (θ : ℝ) := Real.exp (θ*x) * G θ
  have hG0 : G 0 = ∫ y in (0 : ℝ)..x, W y := by simp [G]
  have hJ0 : J 0 = ∫ y in (0 : ℝ)..x, W y := by simp [J,hG0]
  have e : HasDerivWithinAt (fun θ : ℝ => Real.exp (θ*x)) x (Ici 0) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).exp.hasDerivWithinAt (s:=Ici 0))
  have hd : HasDerivWithinAt G (∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0 := hWindow
  have hDW : (∫ y in (0 : ℝ)..x, (-y)*W y) + x * (∫ y in (0 : ℝ)..x, W y) =
      ∫ y in (0 : ℝ)..x, (x-y)*W y := by
    rw [← intervalIntegral.integral_const_mul]
    have hn : IntervalIntegrable (fun y => (-y)*W y) volume 0 x := by
      simpa only [neg_mul, ← Pi.neg_def] using hWy.neg
    rw [← intervalIntegral.integral_add hn (hW.const_mul x)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    ring
  have hJ : HasDerivWithinAt J (∫ y in (0 : ℝ)..x, (x-y)*W y) (Ici 0) 0 := by
    have H : HasDerivWithinAt J
        (x * (∫ y in (0 : ℝ)..x, W y) + ∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0 := by
      simpa only [J, zero_mul, Real.exp_zero, one_mul, hG0] using e.fun_mul hd
    rwa [add_comm, hDW] at H
  have hB := LoeffenRenaud2010.Bridges.esscher_exit_deficit_right_derivative
    ψ J x q φ μ _ _ (W x) hφ.ne' hψ0 hJ0 hψ hJ
  apply identify
    A _ deficit _ φ hφ _ hA hB
  intro θ hθ hθφ
  rw [hStrip θ hθ hθφ]
  have hG : G θ = ∫ y in (0 : ℝ)..x, Real.exp (-θ*y)*W y := by
    apply intervalIntegral.integral_congr
    intro y _
    simp [mul_neg,neg_mul]
  change _ = Real.exp (θ*x) + (q-ψ θ) * J θ - (q-ψ θ)/(φ-θ)*W x
  rw [show J θ = Real.exp (θ*x) * G θ by rfl, hG]
  ring
