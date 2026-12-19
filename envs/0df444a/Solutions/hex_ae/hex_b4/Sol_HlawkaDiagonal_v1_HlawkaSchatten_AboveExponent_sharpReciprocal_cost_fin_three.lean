-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpReciprocal_cost_fin_three
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:24:12.24732+00:00
-- url     : https://prove2.me/submissions/338a1882-3563-4abf-9a44-ad4bf09b4ad3

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Theorems.hex_03.hex_2d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairGapSum_eq_cost
import Theorems.hex_cb.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_gapQuotient
import Theorems.hex_5e.hex_ea.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_tripleGap_eq_cost
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
private theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ _root_.HlawkaSchatten.pairGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
private theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The defining infimum gives the cost inequality for every three-coordinate triple. -/
theorem _root_.solution {p : ℝ} (hp : 1 < p) (x y z : Fin 3 → ℝ) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤ (2 - sharpReciprocal p) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z +
      sharpReciprocal p * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) := by
  have hT : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z :=
    (lpNorm_add hp.le (x + y) z).trans
      (add_le_add (lpNorm_add hp.le x y) (le_refl (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z)))
  have hD : 0 ≤ _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by unfold _root_.HlawkaSchatten.tripleGap; linarith
  have hb : sharpReciprocal p * _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤ _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
    rcases lt_or_eq_of_le hD with hd | hd
    · exact (le_div_iff₀ hd).mp (sharpReciprocal_le_gapQuotient hp x y z hd)
    · rw [← hd, mul_zero]
      exact pairGapSum_nonneg hp.le x y z
  rw [tripleGap_eq_cost, pairGapSum_eq_cost] at hb
  nlinarith only [hb]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
