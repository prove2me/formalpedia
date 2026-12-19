-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_t_score_le_canonical_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:07:39.349037+00:00
-- url     : https://prove2.me/submissions/18e89610-1643-4bb4-afed-def2369761c0

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_11.hex_83.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_TProjectionEndpoints
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_9d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowTIdentity
import Definitions.hex_53.hex_c2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualTEndpointTransport
import Definitions.hex_0a.hex_04.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ActualTProjection
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_83.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualArguments
import Definitions.hex_7e.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualTScore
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
import Theorems.hex_f8.hex_d8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_bonus_real_nonneg
import Theorems.hex_62.hex_9c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_endpoint_real_mem
import Theorems.hex_3e.hex_c8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_real_coefficients_nonneg
import Theorems.hex_16.hex_ae.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_tEndpointPrimal_eq_projection
import Theorems.hex_21.hex_f7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_tFunctional_ge_primal
import Theorems.hex_df.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_column_head_domains
import Theorems.hex_e8.hex_4f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_projected_budget
import Theorems.hex_56.hex_5c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_projected_domains
import Theorems.hex_36.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_t_column_score_le_endpoints
import Theorems.hex_ed.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_actual_low_t_mem
import Theorems.hex_1f.hex_e3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_lowTrialLine
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_80.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_t_projection_diagonal_split
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- Original power tags give exactly the original closed diagonal intervals. -/
private theorem Checks.MainLow.LowParameters.projection_diagonal_interval (P : LowParameters)
    {s h : ℝ} (hs : 0 < s) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (htag : P.ProjectionContains (h ^ s)) :
    h ∈ Set.Icc ((P.endpoints 0 : ℝ) ^ (1 / s)) ((P.endpoints 1 : ℝ) ^ (1 / s)) := by
  have ht : 0 < 1 / s := one_div_pos.mpr hs
  have hh9 := t_projection_diagonal_split hs hh (by norm_num :
    (1 / 9 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  cases hk : P.kind
  · have hp : h ^ s ≤ (1 / 9 : ℝ) := by simpa [LowParameters.ProjectionContains, hk] using htag
    simpa [LowParameters.endpoints, hk, Real.zero_rpow ht.ne', Real.zero_rpow (inv_ne_zero hs.ne')] using hh9.1 hp
  · have hp : (1 / 9 : ℝ) ≤ h ^ s := by simpa [LowParameters.ProjectionContains, hk] using htag
    simpa [LowParameters.endpoints, hk] using hh9.2 hp
  · simpa [LowParameters.endpoints, hk, Real.zero_rpow ht.ne', Real.zero_rpow (inv_ne_zero hs.ne')] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The SAME actual T projection supplies its complete original endpoint angular budget. -/
private theorem SharpTriple.low_t_endpoint_primal_le_functional {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : 0 < stationarityTotal Y.inputs 2) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (hP : P.Admissible) (b : Fin 2) :
    P.tEndpointPrimal (1 / (p - 1)) (P.endpoints b : ℝ) (Y.tColumnThreeProjected 2 2) ≤
      P.tFunctional (1 / (p - 1)) (P.endpoints b)
        (threeNatArguments (Y.mainTAngularArguments (P.endpoints b : ℝ))) := by
  have hd := Y.t_column_projected_domains hp 2 2 hT hw hhead
  have hG (j : Fin 3) : Y.tColumnThreeProjected 2 2 j ∈ Set.Icc (0 : ℝ) 1 := by
    fin_cases j
    · exact hd.1
    · exact hd.2 0
    · exact hd.2 1
  have hb := Y.t_column_projected_budget hp 2 2 hT hw hhead
  have hbudget : sharpReciprocal p * Y.tColumnThreeProjected 2 2 0 +
      (2 - sharpReciprocal p) *
        (Y.tColumnThreeProjected 2 2 1 + Y.tColumnThreeProjected 2 2 2) = 2 := by
    simpa [SharpTriple.tColumnThreeProjected, SharpTriple.tColumnThreeRatios,
      SharpTriple.tProjectedTotal, SharpTriple.tProjectedInput, projectionNext, projectionPrev] using hb
  exact P.tFunctional_ge_primal hP b (actual_low_t_mem hp hp3).1
    (by linarith only [(sharpReciprocal_pos_and_lt_one hp).2])
    (sharpReciprocal_le_lowTrialLine hp hp3) (Y.tColumnThreeProjected 2 2) hG hbudget
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The original actual T score is paid by the same two canonical endpoint functionals. -/
theorem _root_.solution {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : 0 < stationarityTotal Y.inputs 2) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (hP : P.Admissible)
    (htag : P.ProjectionContains (Y.columnAbsRatio 2 2 2 ^ (p - 1))) :
    Y.tColumnActualScore 2 2 (fun j => (P.C j.castSucc 2 : ℝ))
      (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ) ≤
      max
        (P.tFunctional (1 / (p - 1)) (P.endpoints 0)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 0 : ℝ))))
        (P.tFunctional (1 / (p - 1)) (P.endpoints 1)
          (threeNatArguments (Y.mainTAngularArguments (P.endpoints 1 : ℝ)))) := by
  have hs : 0 < p - 1 := by linarith only [two_lt_criticalExponent, hp]
  have hd := Y.column_head_domains hp 2 2 true hw hT (fun _ => hhead)
  have hi := P.projection_diagonal_interval hs (hd.2.2.1 2) htag
  have hC (j : Fin 3) : 0 ≤ (P.C j.castSucc 2 : ℝ) := P.real_coefficients_nonneg hP _ _
  have he (j : Fin 3) : 0 ≤ (P.e j.castSucc : ℝ) := (P.bonus_real_nonneg hP).1 _
  have hscore := Y.t_column_score_le_endpoints hp 2 2 hT hw hhead
    (fun j => (P.C j.castSucc 2 : ℝ)) (fun j => (P.e j.castSucc : ℝ)) (P.C 3 2 : ℝ)
    hC he (Real.rpow_nonneg (P.endpoint_real_mem 0).1 _)
      (Real.rpow_nonneg (P.endpoint_real_mem 1).1 _) hi
  have hG (j : Fin 3) : Y.tColumnThreeProjected 2 2 j ∈ Set.Icc (0 : ℝ) 1 := by
    have h := Y.t_column_projected_domains hp 2 2 hT hw hhead
    fin_cases j
    · exact h.1
    · exact h.2 0
    · exact h.2 1
  have hep (b : Fin 2) :
      tProjectionScore (p - 1) p (Y.tColumnThreeProjected 2 2)
        (fun j => (P.C j.castSucc 2 : ℝ)) (fun j => (P.e j.castSucc : ℝ))
          (P.C 3 2 : ℝ) ((P.endpoints b : ℝ) ^ (1 / (p - 1))) ≤
      P.tFunctional (1 / (p - 1)) (P.endpoints b)
        (threeNatArguments (Y.mainTAngularArguments (P.endpoints b : ℝ))) := by
    have h := Y.low_t_endpoint_primal_le_functional hp hp3 hw hT hhead P hP b
    rw [P.tEndpointPrimal_eq_projection hs (P.endpoint_real_mem b)
      (Y.tColumnThreeProjected 2 2) hG] at h
    simpa only [sub_add_cancel] using h
  exact hscore.trans (max_le_max (hep 0) (hep 1))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
