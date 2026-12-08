-- Prove2me | solution 1 for Noba2018.Periodic.laplaceMixtureWeightedDecay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:14:27.694056+00:00
-- url     : https://prove2.me/submissions/dcbfc225-ebd9-4b19-b909-41f92c4ae2d9

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (A α θ : ℝ) (W : ℝ → ℝ)
    (hθ : α < θ) (hθ' : 0 < θ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ∀ n : ℕ, Tendsto (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) atTop (𝓝 0) := by
  intro n
  have hw := (laplaceMixtureCurve μ A α W hW).1
  let M (y : ℝ) := ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-y*t) ∂μ
  have hM0 (y : ℝ) : 0 ≤ M y := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (pow_nonneg (show 0 ≤ t from le_of_lt ht) _) (Real.exp_pos _).le
  have hMle (y : ℝ) (hy : 1 ≤ y) : M y ≤ M 1 := by
    refine setIntegral_mono_on (laplaceMixtureDerivative μ n y (zero_lt_one.trans_le hy)).2
      (laplaceMixtureDerivative μ n 1 zero_lt_one).2 measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hy) ht'.le)) (pow_nonneg ht'.le _)
  have he (k : ℝ) (hk : 0 < k) : Tendsto (fun y : ℝ => Real.exp (-k*y)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hk))
  have hm : Tendsto (fun y => Real.exp (-θ*y)*M y) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun y => mul_nonneg (Real.exp_pos _).le (hM0 y)))
      (g := fun y => Real.exp (-θ*y)*M 1)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
      exact mul_le_mul_of_nonneg_left (hMle y hy) (Real.exp_pos _).le
    · simpa only [zero_mul] using (he θ hθ').mul_const (M 1)
  have ht := ((he (θ-α) (sub_pos.mpr hθ)).const_mul (A*α^n)).sub (hm.const_mul ((-1:ℝ)^n))
  simp only [mul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [hw n y hy]
  have hE : Real.exp (-(θ-α)*y) = Real.exp (-θ*y)*Real.exp (α*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE]
  change A*α^n*(Real.exp (-θ*y)*Real.exp (α*y))-(-1)^n*(Real.exp (-θ*y)*M y) =
    Real.exp (-θ*y)*(A*α^n*Real.exp (α*y)-(-1)^n*M y)
  ring

