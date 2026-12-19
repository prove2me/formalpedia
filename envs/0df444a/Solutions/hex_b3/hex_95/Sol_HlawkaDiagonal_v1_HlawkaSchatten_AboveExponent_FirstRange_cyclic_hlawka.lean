-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange.cyclic_hlawka
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T07:13:05.89268+00:00
-- url     : https://prove2.me/submissions/bdbb8109-11a2-48df-b7ee-861fe3281589

import Definitions.hex_e4.hex_80.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_CyclicCoordinates
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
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
import Theorems.hex_bd.hex_bb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_first_cut_reciprocal_lower_of_physical_bounds
import Theorems.hex_7f.hex_79.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_exists_finite_physical_normalization
import Theorems.hex_98.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicConstant_le_of_real_constant
import Theorems.hex_c9.hex_e4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hlawka_at_criticalExponent
import Theorems.hex_70.hex_80.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hlawka_iff_cost
import Theorems.hex_b8.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_cost_all
import Theorems.hex_27.hex_c5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_reciprocalCyclic
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
import Theorems.hex_10.hex_89.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpTriple_nonempty
import Theorems.hex_c5.hex_26.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_two_lt_criticalExponent
import Theorems.hex_c1.hex_dc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_one_le_cyclicConstant
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- At the critical endpoint the cyclic maximum is exactly one. -/
private theorem cyclicConstant_criticalExponent : _root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant criticalExponent = 1 := by
  have hp : 1 < criticalExponent := by linarith [two_lt_criticalExponent]
  exact le_antisymm
    (cyclicConstant_le_of_real_constant hp (n := 3) (by norm_num) (hlawka_at_criticalExponent 3))
    (one_le_cyclicConstant hp)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
private theorem sharpReciprocal_eq_of_reciprocal_lower {p : ℝ} (hp : criticalExponent < p)
    (h : 1/_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p ≤ sharpReciprocal p) : sharpReciprocal p = 1/_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p := by
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent]
  exact le_antisymm (sharpReciprocal_le_reciprocalCyclic hp1) h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
private theorem cyclic_hlawka_of_reciprocal_lower {p : ℝ} (hp : criticalExponent < p)
    (h : 1/_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p ≤ sharpReciprocal p) {ι : Type*} [Fintype ι] :
    _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (ι → ℝ) → ℝ) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p) := by
  have he := sharpReciprocal_eq_of_reciprocal_lower hp h
  have hl := (sharpReciprocal_pos_and_lt_one hp).1
  have hh : _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (ι → ℝ) → ℝ) (1/sharpReciprocal p) :=
    (hlawka_iff_cost (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (ι → ℝ) → ℝ) hl).mpr
      (fun x y z => sharpReciprocal_cost_all hp x y z)
  rw [he] at hh
  simpa only [one_div_one_div] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem reciprocal_lower {p : ℝ} (hp : criticalExponent < p) (hpTop : p ≤ 16/5) :
    1/_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p ≤ sharpReciprocal p := by
  let X : SharpTriple p := Classical.choice (sharpTriple_nonempty hp)
  have hp4 : p ≤ (17/4 : ℝ) := by linarith only [hpTop]
  obtain ⟨Y,_hn,_hb,hN,hdiag,hoff,hw,hhead,hTV⟩ :=
    X.exists_finite_physical_normalization hp hp4
  exact Checks.first_cut_reciprocal_lower_of_physical_bounds hp hpTop Y
    hN hdiag hoff hw hhead hTV
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.solution {p : ℝ} (hp : criticalExponent ≤ p) (hpTop : p ≤ 16/5) (n : ℕ) :
    _root_.HlawkaSchatten.HasHlawkaConstant (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p : (Fin n → ℝ) → ℝ) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicConstant p) := by
  rcases lt_or_eq_of_le hp with hstrict | heq
  · exact cyclic_hlawka_of_reciprocal_lower hstrict (reciprocal_lower hstrict hpTop)
  · rw [← heq, cyclicConstant_criticalExponent]
    exact hlawka_at_criticalExponent n
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.FirstRange
