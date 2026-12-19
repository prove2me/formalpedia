-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.tProjectionScore_le_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T00:12:43.949223+00:00
-- url     : https://prove2.me/submissions/eab2f904-45ed-43ec-82ca-e51226e623dd

import Definitions.hex_9f.hex_1a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionConvexity
import Definitions.hex_11.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpoints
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
import Theorems.hex_a7.hex_b2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_convex_mix
import Theorems.hex_a4.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tProjectionCurve_power_convex_mix
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every original T endpoint score is convex on the entire nonnegative diagonal ray. -/
private theorem tProjectionScore_convex {s p diag : ℝ} {G C e : Fin 3 → ℝ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ j, 0 ≤ C j) (he : ∀ j, 0 ≤ e j) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (tProjectionScore s p G C e diag) := by
  refine ⟨convex_Ici _, ?_⟩
  intro H hH K hK a b ha hb hab
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    add_le_add (mul_le_mul_of_nonneg_left
      (tProjectionCurve_convex_mix hs (hG j) hH hK ha hb hab) (hC j))
      (mul_le_mul_of_nonneg_left
        (tProjectionCurve_power_convex_mix hs hp (hG j) hH hK ha hb hab) (he j))
  have hright : (∑ j : Fin 3,
      (C j * (a * tProjectionCurve s (G j) H + b * tProjectionCurve s (G j) K) +
        e j * (a * tProjectionCurve s (G j) H ^ p + b * tProjectionCurve s (G j) K ^ p))) =
      a * (∑ j, (C j * tProjectionCurve s (G j) H + e j * tProjectionCurve s (G j) H ^ p)) +
        b * (∑ j, (C j * tProjectionCurve s (G j) K + e j * tProjectionCurve s (G j) K ^ p)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hright] at hsum
  simp only [tProjectionScore, smul_eq_mul]
  nlinarith only [hsum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- On any original nonnegative closed projection interval the two endpoint scores suffice. -/
theorem _root_.solution {s p diag lo hi H : ℝ} {G C e : Fin 3 → ℝ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hG : ∀ j, G j ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ j, 0 ≤ C j) (he : ∀ j, 0 ≤ e j)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hH : H ∈ Set.Icc lo hi) :
    tProjectionScore s p G C e diag H ≤
      max (tProjectionScore s p G C e diag lo) (tProjectionScore s p G C e diag hi) :=
  (tProjectionScore_convex hs hp hG hC he).le_max_of_mem_Icc hlo hhi hH
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
