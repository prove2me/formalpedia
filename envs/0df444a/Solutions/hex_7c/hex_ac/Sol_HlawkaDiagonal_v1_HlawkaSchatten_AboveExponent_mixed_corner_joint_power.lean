-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.mixed_corner_joint_power
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:33:57.625682+00:00
-- url     : https://prove2.me/submissions/1fb426f3-9cf3-4cc0-8269-80e2d3fe7381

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
import Theorems.hex_ed.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_rpow_overlap_le
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original mixed s-power budget pays the SAME four p-powers with the diagonal subtracted. -/
theorem _root_.solution {s X Z z h Q : ℝ} (hs : 0 < s)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hh : 0 ≤ h) (hQ : 0 ≤ Q)
    (hhZ : h ≤ Z) (hhz : h ≤ z)
    (hbudget : Q ^ s = X ^ s + Z ^ s + z ^ s - h ^ s) :
    X ^ (s + 1) + Z ^ (s + 1) + z ^ (s + 1) - h ^ (s + 1) ≤ Q ^ (s + 1) := by
  let q := (s + 1) / s
  let T := Z ^ s + z ^ s - h ^ s
  have hq : 1 ≤ q := by dsimp only [q]; apply (le_div_iff₀ hs).mpr; linarith only
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpowZ := Real.rpow_le_rpow hh hhZ hs.le
  have hpowz := Real.rpow_le_rpow hh hhz hs.le
  have hT : 0 ≤ T := by dsimp only [T]; linarith only [hpowZ, Real.rpow_nonneg hz s]
  have hoverlap := rpow_overlap_le hq (Real.rpow_nonneg hh s) hpowZ hpowz
  have hadd := rpow_overlap_le (q := q) (a := X ^ s) (b := T) (h := 0) hq le_rfl
    (Real.rpow_nonneg hX s) hT
  rw [Real.zero_rpow hq0.ne', sub_zero, sub_zero] at hadd
  have hsum : (X ^ s) ^ q + (Z ^ s) ^ q + (z ^ s) ^ q - (h ^ s) ^ q ≤
      (X ^ s + T) ^ q := by
    change (Z ^ s) ^ q + (z ^ s) ^ q - (h ^ s) ^ q ≤ T ^ q at hoverlap
    linarith only [hoverlap, hadd]
  have htotal : X ^ s + T = Q ^ s := by dsimp only [T]; linarith only [hbudget]
  have he : s * q = s + 1 := by dsimp only [q]; field_simp [hs.ne']
  rw [htotal, ← Real.rpow_mul hX, ← Real.rpow_mul hZ, ← Real.rpow_mul hz,
    ← Real.rpow_mul hh, ← Real.rpow_mul hQ, he] at hsum
  exact hsum
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
