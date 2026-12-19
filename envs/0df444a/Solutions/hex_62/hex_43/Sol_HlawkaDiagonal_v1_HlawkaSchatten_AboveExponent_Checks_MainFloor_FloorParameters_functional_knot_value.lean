-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor.FloorParameters.functional_knot_value
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:33:03.070189+00:00
-- url     : https://prove2.me/submissions/1a34ccbf-a0d8-4f59-b350-ef2b59c23582

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_7f.hex_63.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFunctional
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
/-- The same g-scaled coefficient matrix is used in the literal and real functionals. -/
private theorem FloorParameters.realC_knot (P : FloorParameters) (k : Fin 5) (j : Fin 4) (i : Fin 3) :
    P.realC (floorKnotG k:ℝ) j i=(P.C k j i:ℝ) := by
  have hfinTwo : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
  have hfin01 : (0 : Fin 3) ≠ 1 := by decide
  have hfin02 : (0 : Fin 3) ≠ 2 := by decide
  have hfin10 : (1 : Fin 3) ≠ 0 := by decide
  have hfin12 : (1 : Fin 3) ≠ 2 := by decide
  have hfin20 : (2 : Fin 3) ≠ 0 := by decide
  have hfin21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases j <;> fin_cases i <;>
    norm_num [FloorParameters.realC,FloorParameters.C,FloorParameters.theta,Rat.cast_mul,Rat.cast_sub, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hfinTwo, hfin01, hfin02, hfin10, hfin12, hfin20, hfin21]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
/-- The original common multiplier keeps its exact constant and knot parameter. -/
private theorem FloorParameters.multiplier_cast (P : FloorParameters) (k : Fin 5) :
    (P.multiplier k:ℝ)=floorKnotT k*(P.d:ℝ)+1/20 := by
  fin_cases k <;> norm_num [FloorParameters.multiplier,floorKnotT,mainKnotK,mainKnotR,curveKnotS,
    Rat.cast_add,Rat.cast_div] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
/-- Every scalar request, including zero entries, has exactly its original real value. -/
private theorem FloorParameters.scalar_knot_value (P : FloorParameters) (k : Fin 5)
    (j : Fin 4) (i : Fin 3) (y : ℝ) :
    (P.scalar k j i).value y=P.scalarFunctional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) i j y := by
  simp only [FloorParameters.scalar,RequestSignature.value,plainValue]
  rw [← P.realC_knot k j i]
  by_cases hj : j=0 <;>
    simp [FloorParameters.scalarFunctional,hj,Rat.cast_mul,Rat.cast_sub,P.multiplier_cast,floorKnotT]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
/-- All four original children and their full common angular offset are retained. -/
private theorem FloorParameters.branch_knot_value (P : FloorParameters) (k : Fin 5)
    (i : Fin 3) (y : ℕ → ℝ) :
    (P.branch k i).value y=P.dFunctional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) i y := by
  norm_num [FloorParameters.branch,BranchSignature.value,FloorParameters.dFunctional,
    FloorParameters.scalar_knot_value,P.multiplier_cast,Finset.sum_range_succ,Fin.sum_univ_succ,Rat.cast_mul] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent HlawkaSchatten.AboveExponent.Checks.Support
open HlawkaSchatten.AboveExponent.Checks.MainLow
/-- The entire literal floor row is the SAME full functional at every closed knot. -/
theorem _root_.solution (P : FloorParameters) (k : Fin 5)
    (y : ℕ → ℕ → ℝ) :
    (P.expectedSignature k).value floorChoose y=
      P.functional (floorKnotT k) (curveKnotL k:ℝ) (floorKnotG k:ℝ) (P.fee k:ℝ) y := by
  norm_num [FloorParameters.expectedSignature,RowSignature.value,floorChoose,
    FloorParameters.functional,FloorParameters.branch_knot_value,Finset.sum_range_succ,Fin.sum_univ_succ] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
