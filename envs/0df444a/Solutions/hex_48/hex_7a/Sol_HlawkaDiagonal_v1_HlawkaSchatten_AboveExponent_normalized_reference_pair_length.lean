-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normalized_reference_pair_length
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:37:56.677502+00:00
-- url     : https://prove2.me/submissions/863b326b-58b9-4f1c-a3bc-1a2e1e8ca4c0

import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_ac.hex_54.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferencePairBinding
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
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
import Theorems.hex_dc.hex_e6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicCoordinates_norm
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_ee.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairReference_norm
import Theorems.hex_4f.hex_a6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_pair_cyclic_coordinates
import Theorems.hex_8a.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_pair_rows
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
private theorem normalizedPairUnit_norm {p tau : ℝ} (hp : 0 < p) (ht1 : tau ≤ 1) (i : Fin 3) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (normalizedPairUnit p tau i) = 1 := by
  rw [← cyclicCoordinates_norm p i, normalized_pair_cyclic_coordinates]
  exact largePairReference_norm hp (by change 0 ≤ (1-tau)/2; linarith only [ht1]) rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
theorem _root_.solution {p tau : ℝ} (hp : 2 < p)
    (ht : tau ∈ Ioo (1/2 : ℝ) 1) :
    (normalizedModel p tau 0).PStar = cyclicReferencePairLength p tau := by
  have ht0 : 0 < tau := by linarith only [ht.1]
  have hr : 0 ≤ (1-tau)/2 := by linarith only [ht.2]
  have hP : 0 < (normalizedModel p tau 0).PStar := by
    change 0 < 2*(3 : ℝ)^(-1/p)/((2-tau)*(1+2*((1-tau)/2)^p)^(-1/p))
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (mul_pos (by linarith only [ht.2]) (Real.rpow_pos_of_pos (by positivity) _))
  have hh : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) 0) = (normalizedModel p tau 0).PStar := by
    rw [normalized_reference_pair_rows (p := p) ht0 ht.2 0,
      lpNorm_smul (by linarith only [hp] : 0 < p), normalizedPairUnit_norm (by linarith only [hp]) ht.2.le,
      abs_of_pos hP, mul_one]
  exact hh.symm.trans ((cyclicReference_norms hp ht).2.2.2.2.2.2 0)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
