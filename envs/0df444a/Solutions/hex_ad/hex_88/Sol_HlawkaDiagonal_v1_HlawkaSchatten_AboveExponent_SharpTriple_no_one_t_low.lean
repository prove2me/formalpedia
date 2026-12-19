-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.no_one_t_low
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:35:31.886334+00:00
-- url     : https://prove2.me/submissions/efaeec40-89f2-4052-9fb7-da64eebb4dc6

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_05.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnHeadCoordinates
import Definitions.hex_6a.hex_66.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowActualDomain
import Definitions.hex_88.hex_58.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainLowBoxes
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
import Theorems.hex_64.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell000_exclude
import Theorems.hex_ab.hex_61.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell001_exclude
import Theorems.hex_1e.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell002_exclude
import Theorems.hex_05.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell003_exclude
import Theorems.hex_4c.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell004_exclude
import Theorems.hex_75.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell005_exclude
import Theorems.hex_61.hex_94.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell006_exclude
import Theorems.hex_45.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell007_exclude
import Theorems.hex_47.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell008_exclude
import Theorems.hex_6e.hex_ba.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell009_exclude
import Theorems.hex_9f.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell010_exclude
import Theorems.hex_e9.hex_5a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell011_exclude
import Theorems.hex_08.hex_b6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell012_exclude
import Theorems.hex_32.hex_04.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell013_exclude
import Theorems.hex_f5.hex_0c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell014_exclude
import Theorems.hex_99.hex_bc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell015_exclude
import Theorems.hex_1d.hex_eb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell016_exclude
import Theorems.hex_80.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell017_exclude
import Theorems.hex_20.hex_ce.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell018_exclude
import Theorems.hex_26.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell019_exclude
import Theorems.hex_5a.hex_86.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_MainLowDispatch_Cell020_exclude
import Theorems.hex_2b.hex_2b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_MainLowDomain_exists_original_box
import Theorems.hex_35.hex_47.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_low_one_t_ordered_domain
import Theorems.hex_39.hex_c0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_low_actual_domain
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
/-- The complete original21-box union, with no default or omitted boundary. -/
private theorem SharpTriple.no_ordered_one_t_low {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (Y : SharpTriple p) (hw : ∀ i,0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (horder : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 1) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (Y.inputs 0)) : False := by
  have hdom := Y.main_low_actual_domain hp hp3 hw hD0 hD1 hT hhead horder
  obtain ⟨c,hbox⟩ := hdom.exists_original_box
  fin_cases c
  · exact Geometry.MainLowDispatch.Cell000.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell001.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell002.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell003.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell004.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell005.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell006.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell007.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell008.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell009.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell010.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell011.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell012.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell013.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell014.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell015.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell016.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell017.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell018.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell019.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
  · exact Geometry.MainLowDispatch.Cell020.exclude hp hp3 Y hw hD0 hD1 hT hhead hdom hbox
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry
/-- The original simultaneous permutation and own-norm transport are paid internally. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p) (hp3 : p ≤ 3)
    (X : SharpTriple p) (k : Fin 3) (hw : ∀ m,0 < stationarityTotal X.inputs m)
    (hT : X.IsTColumn k k) (hD : ∀ m,m≠k → X.IsDColumn m m)
    (hhead : stationarityTotal X.inputs k < X.pairUnit k k) : False := by
  obtain ⟨e,Y,he,hYi,hYn,hYb,hyw,hyD0,hyD1,hyT,hyhead,hyorder,rest⟩ :=
    X.exists_low_one_t_ordered_domain hp hp3 k hw hT hD hhead
  exact Y.no_ordered_one_t_low hp hp3 hyw hyD0 hyD1 hyT hyhead hyorder
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
