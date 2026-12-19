-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.floor_nat_both_endpoint_domains
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:44:15.776276+00:00
-- url     : https://prove2.me/submissions/357d1a7b-400a-49e5-8641-e2aa7d512d54

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_ce.hex_5b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_DDDActualRows
import Definitions.hex_e5.hex_94.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorActualArgumentDomains
import Definitions.hex_c4.hex_f5.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorActualRows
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
import Theorems.hex_6b.hex_d7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_main_floor_actual_input_domain
import Theorems.hex_62.hex_ec.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_d_column_charged_ratios_lt_one
import Theorems.hex_b5.hex_aa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_ddd_total_entry_le_two
import Theorems.hex_a8.hex_33.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_input_le_one
import Theorems.hex_7c.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_floor_rows_nonneg
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor
/-- Both endpoint domains follow from actual strict charges; there is no new angular guard. -/
private theorem SharpTriple.floor_rows_both_endpoint_domains {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (k : Fin 4) (hell : sharpReciprocal p ≤ (curveKnotL k.castSucc:ℝ))
    (i : Fin 3) (j : Fin 4) :
    0 ≤ Y.floorPowerRows i j ∧
      Y.floorPowerRows i j ≤ (if j=0 then 2 else (mainInputCap (curveNext k):ℝ)) ∧
      Y.floorPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k.castSucc:ℝ)) := by
  have hnonneg := Y.floor_rows_nonneg hp hw hD i j
  have hinput (q : Fin 3) : Y.floorPowerRows i q.succ ≤ (mainInputCap (curveNext k):ℝ) ∧
      Y.floorPowerRows i q.succ ≤ (mainInputCap k.castSucc:ℝ) := by
    have hc := (Y.d_column_charged_ratios_lt_one hp i i (hw i) (hD i)).2 q
    have he : Y.floorPowerRows i q.succ=Y.columnAbsRatio i i q^(p-1) := by fin_cases q <;> rfl
    dsimp only [SharpTriple.columnAbsRatio] at he
    rw [← he] at hc
    exact main_floor_actual_input_domain k (Y.floor_rows_nonneg hp hw hD i q.succ)
      (Y.floor_rows_input_le_one hp hw hD i q) hell hc.le
  refine ⟨hnonneg,?_⟩
  fin_cases j
  · have h := Y.ddd_total_entry_le_two hp hw hD i
    simpa [SharpTriple.floorPowerRows] using And.intro h h
  · simpa using hinput 0
  · simpa using hinput 1
  · simpa using hinput 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainFloor
/-- Every finite requested entry of the literal natural-index interface is paid on both endpoints. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (Y : SharpTriple p) (hw : ∀ i,0<stationarityTotal Y.inputs i) (hD : ∀ i,Y.IsDColumn i i)
    (k : Fin 4) (hell : sharpReciprocal p ≤ (curveKnotL k.castSucc:ℝ)) :
    (∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap (curveNext k):ℝ))) ∧
    (∀ i,i<3 → ∀ j,j<4 → 0 ≤ Y.floorNatPowerRows i j ∧
      Y.floorNatPowerRows i j ≤ (if j=0 then 2 else (mainInputCap k.castSucc:ℝ))) := by
  constructor
  · intro i hi j hj
    have h := Y.floor_rows_both_endpoint_domains hp hw hD k hell ⟨i,hi⟩ ⟨j,hj⟩
    have he : Y.floorNatPowerRows i j=Y.floorPowerRows ⟨i,hi⟩ ⟨j,hj⟩ := by
      simp only [SharpTriple.floorNatPowerRows,dif_pos hi,dif_pos hj]
    rw [he]
    exact ⟨h.1,by simpa using h.2.1⟩
  · intro i hi j hj
    have h := Y.floor_rows_both_endpoint_domains hp hw hD k hell ⟨i,hi⟩ ⟨j,hj⟩
    have he : Y.floorNatPowerRows i j=Y.floorPowerRows ⟨i,hi⟩ ⟨j,hj⟩ := by
      simp only [SharpTriple.floorNatPowerRows,dif_pos hi,dif_pos hj]
    rw [he]
    exact ⟨h.1,by simpa using h.2.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
