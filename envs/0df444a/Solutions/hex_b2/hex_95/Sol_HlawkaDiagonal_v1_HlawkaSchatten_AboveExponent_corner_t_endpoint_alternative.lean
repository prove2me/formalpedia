-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.corner_t_endpoint_alternative
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:15:52.2143+00:00
-- url     : https://prove2.me/submissions/d18819bf-d75b-44b8-974b-eedbbded8167

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original T expression is bounded below by one of its two actual interval endpoints. -/
theorem _root_.solution {s P a k T t : ℝ}
    (hs : 1 < s) (hP : 0 < P) (ha : 0 < a) (hk : 0 ≤ k)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    k * P ^ s ≤ k * (P + a * t) ^ s - t ^ s ∨
      k * (P + a * T) ^ s - T ^ s ≤ k * (P + a * t) ^ s - t ^ s := by
  let f := fun x : ℝ => k * (P + a * x) ^ s - x ^ s
  let v := fun x : ℝ => (x / (P + a * x)) ^ (s - 1)
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hden (x : ℝ) (hx : 0 ≤ x) : 0 < P + a * x :=
    add_pos_of_pos_of_nonneg hP (mul_nonneg ha.le hx)
  have hd (x : ℝ) : HasDerivAt f
      (s * (k * a * (P + a * x) ^ (s - 1) - x ^ (s - 1))) x := by
    have h1 := (((hasDerivAt_const x P).add ((hasDerivAt_id x).const_mul a)).rpow_const
      (Or.inr hs.le)).const_mul k
    simp only [Pi.add_apply, id_eq] at h1
    have h2 := Real.hasDerivAt_rpow_const (x := x) (Or.inr hs.le)
    convert! h1.sub h2 using 1 <;> (try dsimp only [f]) <;> ring
  have hdiff : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hmono : MonotoneOn v (Set.Ici 0) := by
    intro x hx y hy hxy
    apply Real.rpow_le_rpow
    · exact div_nonneg hx (hden x hx).le
    · apply (div_le_div_iff₀ (hden x hx) (hden y hy)).mpr
      nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hxy)]
    · exact (sub_pos.mpr hs).le
  have hsign_pos (x : ℝ) (hx : 0 ≤ x) (hv : v x ≤ k * a) :
      0 ≤ deriv f x := by
    rw [(hd x).deriv]
    have hp := Real.rpow_pos_of_pos (hden x hx) (s - 1)
    have hb : x ^ (s - 1) ≤ k * a * (P + a * x) ^ (s - 1) := by
      change (x / (P + a * x)) ^ (s - 1) ≤ k * a at hv
      rw [Real.div_rpow hx (hden x hx).le] at hv
      exact (div_le_iff₀ hp).mp hv
    exact mul_nonneg hs0.le (sub_nonneg.mpr hb)
  have hsign_neg (x : ℝ) (hx : 0 ≤ x) (hv : k * a ≤ v x) :
      deriv f x ≤ 0 := by
    rw [(hd x).deriv]
    have hp := Real.rpow_pos_of_pos (hden x hx) (s - 1)
    have hb : k * a * (P + a * x) ^ (s - 1) ≤ x ^ (s - 1) := by
      change k * a ≤ (x / (P + a * x)) ^ (s - 1) at hv
      rw [Real.div_rpow hx (hden x hx).le] at hv
      exact (le_div_iff₀ hp).mp hv
    exact mul_nonpos_of_nonneg_of_nonpos hs0.le (sub_nonpos.mpr hb)
  by_cases hv : v t ≤ k * a
  · have hm : MonotoneOn f (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro x hx
      have hxi : x ∈ Set.Icc (0 : ℝ) t := interior_subset hx
      exact hsign_pos x hxi.1 ((hmono hxi.1 ht.1 hxi.2).trans hv)
    have hbound := hm ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    left
    simpa only [f, mul_zero, add_zero, Real.zero_rpow hs0.ne', sub_zero] using hbound
  · have hm : AntitoneOn f (Set.Icc t T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t T) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro x hx
      have hxi : x ∈ Set.Icc t T := interior_subset hx
      exact hsign_neg x (ht.1.trans hxi.1)
        ((le_of_not_ge hv).trans (hmono ht.1 (ht.1.trans hxi.1) hxi.1))
    exact Or.inr (hm ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
