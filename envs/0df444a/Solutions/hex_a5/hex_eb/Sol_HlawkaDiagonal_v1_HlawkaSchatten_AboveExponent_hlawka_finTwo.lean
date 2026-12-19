-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.hlawka_finTwo
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:23.127718+00:00
-- url     : https://prove2.me/submissions/aeb1507c-d510-45f4-a59e-74f335511462

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_44.hex_6d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_PlaneKernel
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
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
import Theorems.hex_47.hex_8b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_integrable_planeDensity_abs
import Theorems.hex_0c.hex_b3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_lpNorm_finTwo_eq_integral
import Theorems.hex_41.hex_49.Thm_HlawkaDiagonal_v1_HlawkaSchatten_abs_pair_sums_le
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
private noncomputable def planeLinear (t : ℝ) (v : Fin 2 → ℝ) : ℝ := v 0 - t * v 1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
private theorem planeLinear_add (t : ℝ) (v w : Fin 2 → ℝ) :
    planeLinear t (v + w) = planeLinear t v + planeLinear t w := by
  simp only [planeLinear, Pi.add_apply]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
private noncomputable def planeKernelEval (p : ℝ) (v : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  |planeLinear t v| * planeDensity p t
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
private theorem density_nonneg {p : ℝ} (hp : 2 < p) (t : ℝ) : 0 ≤ planeDensity p t := by
  unfold planeDensity
  have h : 0 ≤ (p - 1) / 2 := by linarith
  exact mul_nonneg (mul_nonneg h (Real.rpow_nonneg (abs_nonneg t) _))
    (Real.rpow_nonneg (by positivity) _)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
private theorem kernel_integrable {p : ℝ} (hp : 2 < p) (v : Fin 2 → ℝ) :
    Integrable (planeKernelEval p v) := by
  exact integrable_planeDensity_abs hp (v 0) (v 1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
private theorem kernel_integral {p : ℝ} (hp : 2 < p) (v : Fin 2 → ℝ) :
    (∫ t : ℝ, planeKernelEval p v t) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
  have hv : (![v 0, v 1] : Fin 2 → ℝ) = v := by
    ext i
    fin_cases i <;> rfl
  have h := lpNorm_finTwo_eq_integral hp (v 0) (v 1)
  rw [hv] at h
  exact h.symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction MeasureTheory
theorem _root_.solution {p : ℝ} (hp : 2 < p) (a b c : Fin 2 → ℝ) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c) := by
  have hi (v : Fin 2 → ℝ) := kernel_integrable hp v
  have i₂ (v w : Fin 2 → ℝ) : Integrable (fun t =>
      planeKernelEval p v t + planeKernelEval p w t) := (hi v).add (hi w)
  have i₃ (v w u : Fin 2 → ℝ) : Integrable (fun t =>
      planeKernelEval p v t + planeKernelEval p w t + planeKernelEval p u t) :=
    (i₂ v w).add (hi u)
  have hwise (t : ℝ) :
      planeKernelEval p (a + b) t + planeKernelEval p (a + c) t +
          planeKernelEval p (b + c) t ≤
        planeKernelEval p a t + planeKernelEval p b t + planeKernelEval p c t +
          planeKernelEval p (a + b + c) t := by
    have h := mul_le_mul_of_nonneg_right
      (abs_pair_sums_le (planeLinear t a) (planeLinear t b) (planeLinear t c))
      (density_nonneg hp t)
    simpa only [planeKernelEval, planeLinear_add, add_mul] using h
  have hInt := integral_mono (((hi (a + b)).add (hi (a + c))).add (hi (b + c)))
    ((((hi a).add (hi b)).add (hi c)).add (hi (a + b + c))) hwise
  change (∫ t : ℝ, planeKernelEval p (a + b) t + planeKernelEval p (a + c) t +
      planeKernelEval p (b + c) t) ≤
    (∫ t : ℝ, planeKernelEval p a t + planeKernelEval p b t + planeKernelEval p c t +
      planeKernelEval p (a + b + c) t) at hInt
  rw [integral_add (i₂ (a + b) (a + c)) (hi (b + c)),
    integral_add (hi (a + b)) (hi (a + c)),
    integral_add (i₃ a b c) (hi (a + b + c)),
    integral_add (i₂ a b) (hi c), integral_add (hi a) (hi b)] at hInt
  simpa only [kernel_integral hp, pairSizeSum, inputSizeSum] using hInt
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
