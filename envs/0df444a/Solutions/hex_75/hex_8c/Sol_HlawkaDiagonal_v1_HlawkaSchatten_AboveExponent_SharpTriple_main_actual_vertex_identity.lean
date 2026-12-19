-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.main_actual_vertex_identity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:54:35.30614+00:00
-- url     : https://prove2.me/submissions/6d22ad0a-31be-48ea-9981-583e4997c22e

import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_f3.hex_45.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualFeatures
import Definitions.hex_7f.hex_3e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportAffine
import Definitions.hex_78.hex_e3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportCoefficients
import Definitions.hex_00.hex_23.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportIdentity
import Definitions.hex_29.hex_aa.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainSupportLower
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
import Theorems.hex_a5.hex_7d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_mainFeatureValue_coefficients_mix
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The SAME actual capped support is exactly its fixed primal feature functional. -/
private theorem SharpTriple.main_feature_value_identity {p : ℝ} (Y : SharpTriple p)
    (theta : Fin 3 → ℝ) (e : Fin 4 → ℝ) (u : ℝ) :
    mainFeatureValue (mainSupportCoefficient (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) theta u)
      Y.mainFeatures e Y.mainBonusFeatures = Y.mainTActualScore theta e u := by
  unfold mainFeatureValue
  rw [Fintype.sum_prod_type]
  simp [SharpTriple.mainFeatures, SharpTriple.mainBonusFeatures, mainSupportCoefficient,
    SharpTriple.mainTActualScore, SharpTriple.mainColumnLinearScore,
    SharpTriple.mainTRowBonus, Fin.sum_univ_three, Fin.sum_univ_four]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- Exact original vertex combination with one fixed theta and one SAME actual feature array. -/
theorem _root_.solution {p : ℝ} {ι : Type*} [Fintype ι]
    (Y : SharpTriple p) (w : ι → ℝ) (n : ι → Fin 3 → ℝ) (u : ι → ℝ)
    (e : ι → Fin 4 → ℝ) (theta : Fin 3 → ℝ)
    (hw : (∑ v, w v) = 1) (hn : ∀ j, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j) = ∑ v, w v * n v j) :
    Y.mainTActualScore theta (fun j => ∑ v, w v * e v j) (∑ v, w v * u v) =
      ∑ v, w v * mainFeatureValue (mainSupportCoefficient (n v) theta (u v))
        Y.mainFeatures (e v) Y.mainBonusFeatures := by
  rw [← Y.main_feature_value_identity theta (fun j => ∑ v, w v * e v j) (∑ v, w v * u v)]
  have hnorm : (fun j => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs j)) = fun j => ∑ v, w v * n v j := by
    funext j
    exact hn j
  rw [hnorm]
  exact mainFeatureValue_coefficients_mix w n u theta e Y.mainFeatures Y.mainBonusFeatures hw
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
