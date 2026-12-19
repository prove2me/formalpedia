-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.sharpTriple_comparison_close
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:40:28.716145+00:00
-- url     : https://prove2.me/submissions/bc2afebd-c319-45f2-a824-268ff577f8ca

import Definitions.hex_dc.hex_a1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Affine
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_0e.hex_a3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_stationarity

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private noncomputable def comparisonResidual (p mu : ℝ) (X : SharpTriple p) : ℝ :=
  (2 - mu) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) +
    mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X.inputs) -
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private noncomputable def comparisonLinear (p mu : ℝ) (X : SharpTriple p)
    (Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ m,
    ((2 - mu) * _root_.HlawkaSchatten.powerGradient p (X.inputs i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) +
      mu * _root_.HlawkaSchatten.powerGradient p (stationarityTotal X.inputs m) -
      _root_.HlawkaSchatten.powerGradient p (stationarityPair X.inputs (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (projectionNext i))) -
      _root_.HlawkaSchatten.powerGradient p (stationarityPair X.inputs (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (projectionPrev i)))) * Y i m
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sharpTriple_comparison_affine {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (mu : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    comparisonResidual p mu X = -(mu - sharpReciprocal p) *
      (inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1) ∧
    comparisonLinear p mu X Y = -(mu - sharpReciprocal p) * comparisonAlignment p X Y := by
  constructor
  · unfold comparisonResidual
    rw [X.cost_eq]
    simp only [X.total_one]
    ring
  · have hcoefficient (i m : Fin 3) :
        (2 - mu) * _root_.HlawkaSchatten.powerGradient p (X.inputs i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) +
          mu * _root_.HlawkaSchatten.powerGradient p (stationarityTotal X.inputs m) -
          _root_.HlawkaSchatten.powerGradient p (stationarityPair X.inputs (projectionNext i) m /
            _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (projectionNext i))) -
          _root_.HlawkaSchatten.powerGradient p (stationarityPair X.inputs (projectionPrev i) m /
            _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X.inputs (projectionPrev i))) =
        (sharpReciprocal p - mu) *
          (_root_.HlawkaSchatten.powerGradient p (X.inputs i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X.inputs i)) -
            _root_.HlawkaSchatten.powerGradient p (stationarityTotal X.inputs m)) := by
      have hs := X.stationarity hp i m
      nlinarith only [hs]
    unfold comparisonLinear
    simp_rw [hcoefficient]
    unfold comparisonAlignment
    simp only [stationarityTotal, Fin.sum_univ_three, Finset.sum_apply]
    ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private noncomputable def targetCost (p mu : ℝ) (Z : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (2 - mu) * (∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Z i)) + mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Z) -
    ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Z i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private noncomputable def supportCost (p mu : ℝ) (Z Y : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (2 - mu) * (∑ i, normSupportDefect p (Z i) (Y i)) +
    mu * normSupportDefect p (stationarityTotal Z) (stationarityTotal Y) -
      ∑ i, normSupportDefect p (stationarityPair Z i) (stationarityPair Y i)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private noncomputable def supportGradient (p mu : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (i m : Fin 3) : ℝ :=
  (2 - mu) * _root_.HlawkaSchatten.powerGradient p (Y i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y i)) +
    mu * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y)) -
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionNext i))) -
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionPrev i)))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem pair_norm_sum (p : ℝ) (Z : Fin 3 → Fin 3 → ℝ) :
    (∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Z i)) =
      pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Z 0) (Z 1) (Z 2) := by
  have h0 : stationarityPair Z 0 = Z 1 + Z 2 := by
    unfold stationarityPair stationarityTotal
    simp only [Fin.sum_univ_three]
    abel
  have h1 : stationarityPair Z 1 = Z 0 + Z 2 := by
    unfold stationarityPair stationarityTotal
    simp only [Fin.sum_univ_three]
    abel
  have h2 : stationarityPair Z 2 = Z 0 + Z 1 := by
    unfold stationarityPair stationarityTotal
    simp only [Fin.sum_univ_three]
    abel
  rw [Fin.sum_univ_three, h0, h1, h2]
  unfold pairSizeSum
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem targetCost_eq (p mu : ℝ) (Z : Fin 3 → Fin 3 → ℝ) :
    targetCost p mu Z =
      (2 - mu) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Z 0) (Z 1) (Z 2) +
        mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Z) - pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Z 0) (Z 1) (Z 2) := by
  unfold targetCost
  rw [pair_norm_sum]
  simp only [Fin.sum_univ_three, inputSizeSum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem supportCost_expand (p mu : ℝ) (Z Y : Fin 3 → Fin 3 → ℝ) :
    supportCost p mu Z Y = targetCost p mu Z -
      ∑ i, ∑ m, supportGradient p mu Y i m * Z i m := by
  unfold supportCost normSupportDefect targetCost supportGradient
  simp only [stationarityPair, stationarityTotal, Fin.sum_univ_three, Finset.sum_apply,
    Pi.sub_apply, Pi.add_apply]
  norm_num [projectionNext, projectionPrev, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
private theorem sharpTriple_comparison_cost_identities {p : ℝ} (_hp : criticalExponent < p)
    (X : SharpTriple p) (mu : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (hY : ∀ i m : Fin 3,
      (2 - mu) * _root_.HlawkaSchatten.powerGradient p (Y i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y i)) +
        mu * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y)) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionPrev i)))) :
    comparisonForwardCost p mu X Y = comparisonResidual p mu X ∧
      comparisonReverseCost p mu X Y =
        ((2 - mu) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) +
          mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y) -
            pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2)) - comparisonLinear p mu X Y := by
  have hz : (∑ i, ∑ m, supportGradient p mu Y i m * X.inputs i m) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro m _
    have he : supportGradient p mu Y i m = 0 := by
      unfold supportGradient
      nlinarith only [hY i m]
    rw [he, zero_mul]
  change supportCost p mu X.inputs Y = comparisonResidual p mu X ∧
    supportCost p mu Y X.inputs = _
  constructor
  · rw [supportCost_expand, hz, sub_zero, targetCost_eq]
    rfl
  · rw [supportCost_expand, targetCost_eq]
    congr 1
    unfold supportGradient comparisonLinear
    rw [X.total_one]
    simp only [div_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (X : SharpTriple p) (mu theta : ℝ) (Y : Fin 3 → Fin 3 → ℝ)
    (hY : ∀ i m : Fin 3,
      (2 - mu) * _root_.HlawkaSchatten.powerGradient p (Y i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y i)) +
        mu * _root_.HlawkaSchatten.powerGradient p (stationarityTotal Y m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y)) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair Y (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair Y (projectionPrev i))))
    (hYeq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) =
      (2 - mu) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) +
        mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y))
    (hpositive : 0 <
      inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X.inputs 0) (X.inputs 1) (X.inputs 2) - 1 +
        theta * comparisonAlignment p X Y)
    (hcurvature : 0 ≤ comparisonForwardCost p mu X Y - theta * comparisonReverseCost p mu X Y) :
    mu ≤ sharpReciprocal p := by
  obtain ⟨hf, hr⟩ := sharpTriple_comparison_cost_identities hp X mu Y hY
  have hYzero : (2 - mu) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) +
      mu * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal Y) - pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (Y 0) (Y 1) (Y 2) = 0 := by
    rw [hYeq]
    ring
  rw [hYzero, zero_sub] at hr
  have ha := sharpTriple_comparison_affine hp X mu Y
  rw [hf, hr, ha.1, ha.2] at hcurvature
  by_contra h
  have hd : 0 < mu - sharpReciprocal p := sub_pos.mpr (lt_of_not_ge h)
  have hnegative := mul_pos hd hpositive
  nlinarith only [hcurvature, hnegative]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
