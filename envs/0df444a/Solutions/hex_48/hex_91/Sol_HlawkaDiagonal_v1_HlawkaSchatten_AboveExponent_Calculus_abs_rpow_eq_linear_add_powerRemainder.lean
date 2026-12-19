-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.abs_rpow_eq_linear_add_powerRemainder
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:42:25.668721+00:00
-- url     : https://prove2.me/submissions/85c2e26e-3244-496d-8c88-1d47e030fb90

import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_a2.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_contDiff_two_abs_rpow
import Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope
import Theorems.hex_a2.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_taylor_one_integral

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open Set
open scoped ContDiff
/-- Exact signed-power integral remainder, with no nonzero or sign assumption. -/
private theorem abs_rpow_integral_identity {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |a + b| ^ p = |a| ^ p + p * |a| ^ (p - 2) * a * b +
      p * (p - 1) * b ^ 2 *
        ∫ t in (0 : ℝ)..1, (1 - t) * |a + t * b| ^ (p - 2) := by
  let f : ℝ → ℝ := fun t => |a + t * b| ^ p
  have hf : ContDiff ℝ 2 f :=
    (contDiff_two_abs_rpow hp).comp
      (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hd : deriv f = fun t => p * (|a + t * b| ^ (p - 2) * (a + t * b)) * b := by
    funext t
    have hh := (hasDerivAt_abs_rpow (a + t * b) (by linarith : 1 < p)).comp t
      (((hasDerivAt_id t).mul_const b).const_add a)
    simpa only [f, Function.comp_def, id_eq, one_mul, mul_assoc] using hh.deriv
  have hd2 : deriv (deriv f) =
      fun t => p * (p - 1) * |a + t * b| ^ (p - 2) * b ^ 2 := by
    rw [hd]
    funext t
    have hh := (((hasDerivAt_signedPowerSlope hp (a + t * b)).comp t
      (((hasDerivAt_id t).mul_const b).const_add a)).const_mul p).mul_const b
    convert! hh.deriv using 1; ring
  have ht := taylor_one_integral hf
  rw [hd2, hd] at ht
  have hi : (∫ t in (0 : ℝ)..1,
        (1 - t) * (p * (p - 1) * |a + t * b| ^ (p - 2) * b ^ 2)) =
      p * (p - 1) * b ^ 2 *
        ∫ t in (0 : ℝ)..1, (1 - t) * |a + t * b| ^ (p - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hi] at ht
  simpa only [f, zero_mul, one_mul, add_zero, mul_assoc] using ht
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
open MeasureTheory
open HlawkaSchatten.DiagonalConstruction
/-- Exact second-order power identity for every signed chord. -/
theorem _root_.solution {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |x| ^ p = |y| ^ p + p * (|y| ^ (p - 2) * y) * (x - y) +
      p * powerRemainder p x y * (x - y) ^ 2 := by
  have h := abs_rpow_integral_identity hp y (x - y)
  have hxy : y + (x - y) = x := by ring
  rw [hxy] at h
  calc
    |x| ^ p = |y| ^ p + p * |y| ^ (p - 2) * y * (x - y) +
        p * (p - 1) * (x - y) ^ 2 *
          ∫ t in (0 : ℝ)..1, (1 - t) * |y + t * (x - y)| ^ (p - 2) := h
    _ = _ := by unfold powerRemainder; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
