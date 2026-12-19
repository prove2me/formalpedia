-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.oneT_high_physical_charge_bounds
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:28:44.591249+00:00
-- url     : https://prove2.me/submissions/9666dd1d-56c8-40ab-b442-af7edff1a650

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_7d.hex_ab.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodeCoverage
import Definitions.hex_82.hex_a6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_HighFinal_HigherNodes
import Definitions.hex_5f.hex_99.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveHighBounds
import Definitions.hex_28.hex_db.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Reduction_TrialCurveValues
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
import Theorems.hex_88.hex_a0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_charge_gap_ge_endpoint
import Theorems.hex_89.hex_f8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_charge_gap_row
import Theorems.hex_94.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_charge_power_le_endpoint
import Theorems.hex_cd.hex_e2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_charge_upper_row
import Theorems.hex_09.hex_7c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_HighFinal_charge_upper_tail
import Theorems.hex_9e.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_high_curve_bound
import Theorems.hex_40.hex_4e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_oneT_high_curve_tail
import Theorems.hex_22.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_le_upperCurve
import Theorems.hex_e2.hex_fb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_sharpReciprocal_pos_and_lt_one
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HighFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Checks.HighFinal
/-- The same actual sharp reciprocal has the original row's L upper and angular-gap lower. -/
theorem _root_.solution {p : ℝ} (hp : criticalExponent < p)
    (hp3 : 3 ≤ p) (hp4 : p ≤ 17 / 4) (row : Fin 6)
    (hlo : (oneTHighLower row : ℝ) ≤ p - 1) (hhi : p - 1 ≤ ((parameterAt row).U : ℝ)) :
    let ell := sharpReciprocal p
    let q := p / (p - 1)
    ell ^ q ≤ ((parameterAt row).L : ℝ) ∧
      ((parameterAt row).D : ℝ) ≤ (2 - ell) ^ q + ell ^ q - 2 := by
  let ell := sharpReciprocal p
  let s := p - 1
  let P := parameterAt row
  have hs : 0 < s := by dsimp only [s]; linarith only [hp3]
  have hell := sharpReciprocal_pos_and_lt_one hp
  have hcurve := sharpReciprocal_le_upperCurve hp hp4
  have hE := oneT_high_curve_bound row hlo
  have hellE : ell ≤ (oneTHighReciprocal row : ℝ) := hcurve.trans hE
  have hE1 : (oneTHighReciprocal row : ℝ) ≤ 1 := by
    fin_cases row <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, oneTHighReciprocal]
  have hq : p / (p - 1) = 1 + 1 / s := by
    dsimp only [s] at hs ⊢
    field_simp [hs.ne']
    ring
  dsimp only
  rw [hq]
  constructor
  · by_cases hrow : row.val < 5
    · exact (charge_power_le_endpoint hs hhi hell.1.le hellE hE1).trans (charge_upper_row row hrow)
    · have heq : row = 5 := Fin.ext (by omega)
      subst row
      change ell ^ (1 + 1 / s) ≤ ((parameterAt 5).L : ℝ)
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, parameterAt, parameters]
      by_cases hsplit : s ≤ 14 / 5
      · have hbound : ell ≤ (383 / 500 : ℝ) := by norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, oneTHighReciprocal] at hellE; exact hellE
        simpa only [one_div, ell] using
          (charge_power_le_endpoint hs hsplit hell.1.le hbound (by norm_num)).trans charge_upper_tail.1
      · have ht : (14 / 5 : ℝ) ≤ p - 1 := (lt_of_not_ge hsplit).le
        have hbound : ell ≤ (723 / 1000 : ℝ) := hcurve.trans (oneT_high_curve_tail ht)
        have hstop : s ≤ (13 / 4 : ℝ) := by dsimp only [s]; linarith only [hp4]
        simpa only [one_div, ell] using
          (charge_power_le_endpoint hs hstop hell.1.le hbound (by norm_num)).trans charge_upper_tail.2
  · exact (charge_gap_row row).trans
      (charge_gap_ge_endpoint hs hhi ⟨hell.1.le, hell.2.le⟩ hellE hE1)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
