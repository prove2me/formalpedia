-- Prove2me | solution 1 for LoeffenRenaud2010.lemma22
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:49:23.374321+00:00
-- url     : https://prove2.me/submissions/af89b5b2-ad6c-4f83-bb7a-77b2a93c32f7

import Theorems.hex_3d.hex_44.Thm_LoeffenRenaud2010_Bridges_positive_bounded_logconvex_extension_at_zero
import Theorems.hex_2d.hex_a6.Thm_LoeffenRenaud2010_Bridges_volterra_factorial_bound
import Theorems.hex_b3.hex_c9.Thm_LoeffenRenaud2010_Bridges_continuous_renewal_density_sum_volterra
import Theorems.hex_15.hex_69.Thm_LoeffenRenaud2010_Bridges_positive_volterra_solution_log_convex
import Theorems.hex_86.hex_0d.Thm_LoeffenRenaud2010_Bridges_renewalPower_sum_from_densities
import Theorems.hex_45.hex_01.Thm_LoeffenRenaud2010_lemma21
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution
    (f : ℝ → ℝ)
    (hmeas : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
      IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0)) :
    ∃ z : ℝ → ℝ, LoeffenRenaud2010.LogConvex z ∧
      (∀ x ≥ (0 : ℝ),
        Summable (fun n : ℕ => LoeffenRenaud2010.renewalPower f n x) ∧
        IntervalIntegrable z volume 0 x ∧
        (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) =
          1 + ∫ s in (0 : ℝ)..x, z s) := by
  rcases hLC with hzK | ⟨hfP,hlog⟩
  · refine ⟨fun _ => 0, Or.inl (fun _ _ => rfl), ?_⟩
    intro x hx
    let R := LoeffenRenaud2010.renewalPower f
    have hR (n : ℕ) : R (n+1) x = 0 := by
      have hh : R (n+1) x = ∫ y in (0 : ℝ)..x, R n (x-y) * f y := if_pos hx
      rw [hh, intervalIntegral.integral_of_le hx]
      have hEq : EqOn (fun y => R n (x-y)*f y) (fun _ => (0 : ℝ)) (Ioc 0 x) := by
        intro y hy
        simp [hzK y hy.1]
      rw [setIntegral_congr_fun measurableSet_Ioc hEq, integral_zero]
    have hs0 : Summable (fun n => R (n+1) x) := by simp_rw [hR]; exact summable_zero
    have hs : Summable (fun n => R n x) := (summable_nat_add_iff 1).mp hs0
    refine ⟨hs, intervalIntegrable_const, ?_⟩
    rw [hs.tsum_eq_zero_add]
    simp_rw [hR]
    rw [tsum_zero, intervalIntegral.integral_zero, show R 0 x = 1 from if_pos hx]
  · obtain ⟨M,hM⟩ := hbound
    have hM0 : 0 ≤ M := ((hfP 1 zero_lt_one).le).trans (hM 1 zero_lt_one)
    obtain ⟨g,heq,hg,hgB⟩ := LoeffenRenaud2010.Bridges.positive_bounded_logconvex_extension_at_zero f M hfP hlog hM
    have hgB' : ∀ x ≥ (0 : ℝ), 0 ≤ g x ∧ g x ≤ M :=
      fun x hx => ⟨(hgB x hx).1.le,(hgB x hx).2⟩
    have hGlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (g x)) :=
      hlog.congr (fun _ hx => congrArg Real.log (heq hx).symm)
    let F : ℕ → ℝ → ℝ := Nat.rec g (fun _ a x => ∫ y in (0 : ℝ)..x, a (x-y)*g y)
    have hF0 (x : ℝ) (_hx : 0 ≤ x) : F 0 x = g x := rfl
    have hFR (n : ℕ) (x : ℝ) (_hx : 0 ≤ x) :
        F (n+1) x = ∫ y in (0 : ℝ)..x, F n (x-y) * g y := rfl
    have hFA := LoeffenRenaud2010.Bridges.volterra_factorial_bound g F M M hM0 hM0 hg hgB' hg hgB' hFR
    let z (x : ℝ) := ∑' n, F n x
    obtain ⟨hzcont,hzB,hVol⟩ := LoeffenRenaud2010.Bridges.continuous_renewal_density_sum_volterra g F M hM0 hg hgB' hFA hF0 hFR
    have hzP (x : ℝ) (hx : 0 < x) : 0 < z x := ((hgB x hx.le).1).trans_le (hzB x hx.le).2
    have hVol' (x : ℝ) (hx : 0 ≤ x) : z x = g x + ∫ y in (0 : ℝ)..x, g y * z (x-y) := by
      simpa only [z, mul_comm] using hVol x hx
    have hzLC := LoeffenRenaud2010.Bridges.positive_volterra_solution_log_convex g z M hM0 hg hzcont hgB'
      (fun x hx => (hgB x hx.le).1) hzP hGlog hVol' LoeffenRenaud2010.lemma21
    exact ⟨z, hzLC, LoeffenRenaud2010.Bridges.renewalPower_sum_from_densities f g F M hM0 heq hg hFA hF0 hFR⟩

#print axioms solution
