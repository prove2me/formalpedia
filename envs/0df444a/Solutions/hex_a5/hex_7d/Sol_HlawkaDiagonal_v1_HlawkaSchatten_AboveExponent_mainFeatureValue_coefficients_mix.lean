-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mainFeatureValue_coefficients_mix
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:41.4626+00:00
-- url     : https://prove2.me/submissions/8dbcb577-65f7-4e97-950a-0360240b004a

import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
import Definitions.hex_78.hex_e3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportCoefficients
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

/-- The original supported coefficients are affine in lengths and extra weight at one fixed theta. -/
private theorem mainSupportCoefficient_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ) (theta : Fin 3 → ℝ)
    (hw : (∑ v, w v) = 1) (j : Fin 4) (i : Fin 3) :
    mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v) j i =
      ∑ v, w v * mainSupportCoefficient (n v) theta (u v) j i := by
  fin_cases j
  · change theta i = ∑ v, w v * theta i
    rw [← Finset.sum_mul, hw, one_mul]
  · change (∑ v, w v * n v 0) * (if i = 0 then theta i else 1 - theta i) =
      ∑ v, w v * (n v 0 * (if i = 0 then theta i else 1 - theta i))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · change (∑ v, w v * n v 1) * (if i = 1 then theta i else 1 - theta i) =
      ∑ v, w v * (n v 1 * (if i = 1 then theta i else 1 - theta i))
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · change (∑ v, w v * n v 2) * (if i = 2 then theta i else 1 - theta i) +
      (∑ v, w v * u v) =
        ∑ v, w v * (n v 2 * (if i = 2 then theta i else 1 - theta i) + u v)
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Finite weighted dot products preserve exactly the SAME fixed feature vector. -/
private theorem weighted_feature_dot {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (f : ι → κ → ℝ) (g : κ → ℝ) :
    (∑ k, (∑ v, w v * f v k) * g k) = ∑ v, w v * (∑ k, f v k * g k) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Common primal scores are linear in coefficients and bonuses on one SAME feature array. -/
private theorem mainFeatureValue_mix {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (C : ι → Fin 4 → Fin 3 → ℝ) (e : ι → Fin 4 → ℝ)
    (F : Fin 4 → Fin 3 → ℝ) (B : Fin 4 → ℝ) :
    mainFeatureValue (fun j i => ∑ v, w v * C v j i) F (fun j => ∑ v, w v * e v j) B =
      ∑ v, w v * mainFeatureValue (C v) F (e v) B := by
  have hc := weighted_feature_dot w (fun v (k : Fin 4 × Fin 3) => C v k.1 k.2)
    (fun k => F k.1 k.2)
  have he := weighted_feature_dot w e B
  unfold mainFeatureValue
  rw [hc, he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original fixed-theta vertex combination is a common primal identity, not a dual interpolation. -/
theorem _root_.solution {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ) (theta : Fin 3 → ℝ)
    (e : ι → Fin 4 → ℝ) (F : Fin 4 → Fin 3 → ℝ) (B : Fin 4 → ℝ)
    (hw : (∑ v, w v) = 1) :
    mainFeatureValue
      (mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v))
      F (fun j => ∑ v, w v * e v j) B =
        ∑ v, w v * mainFeatureValue (mainSupportCoefficient (n v) theta (u v)) F (e v) B := by
  have hc : mainSupportCoefficient (fun k => ∑ v, w v * n v k) theta (∑ v, w v * u v) =
      fun j i => ∑ v, w v * mainSupportCoefficient (n v) theta (u v) j i := by
    funext j i
    exact mainSupportCoefficient_mix w n u theta hw j i
  rw [hc]
  exact mainFeatureValue_mix w (fun v => mainSupportCoefficient (n v) theta (u v)) e F B
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
