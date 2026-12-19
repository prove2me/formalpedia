-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normalized_reference_pair_rows
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:19:29.864607+00:00
-- url     : https://prove2.me/submissions/671712f5-879e-49aa-be04-f6db75f7c3da

import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_ac.hex_54.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_ReferencePairBinding
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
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
import Theorems.hex_e7.hex_1d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normalized_reference_a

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
private theorem normalized_pair_scale {p tau : ℝ} (ht0 : 0 < tau) (ht1 : tau < 1) :
    (normalizedModel p tau 0).PStar*(normalizedModel p tau 0).C = 2*cyclicReferenceScale p tau := by
  have hr : 0 ≤ (1-tau)/2 := by linarith only [ht1]
  have hC : 0 < (1+2*((1-tau)/2)^p)^(-1/p) := Real.rpow_pos_of_pos (by positivity) _
  have hroot : 0 < (3 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have ha := normalized_reference_a p tau 0
  change (3 : ℝ)^(-1/p) = 1/(3 : ℝ)^(1/p) at ha
  change (2*(3 : ℝ)^(-1/p)/((2-tau)*(1+2*((1-tau)/2)^p)^(-1/p)))*
      (1+2*((1-tau)/2)^p)^(-1/p) = 2*(1/((3 : ℝ)^(1/p)*(2-tau)))
  rw [ha]
  field_simp [hC.ne', hroot.ne', (by linarith only [ht1] : 2-tau ≠ 0)]
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.SourceTemplate Set
theorem _root_.solution {p tau : ℝ} (ht0 : 0 < tau) (ht1 : tau < 1) (i : Fin 3) :
    stationarityPair (cyclicReference p tau) i =
      (normalizedModel p tau 0).PStar • normalizedPairUnit p tau i := by
  let C := (normalizedModel p tau 0).C
  let r := (normalizedModel p tau 0).r
  let P := (normalizedModel p tau 0).PStar
  have hscale : P*C = 2*cyclicReferenceScale p tau := normalized_pair_scale (p := p) ht0 ht1
  have hother : P*(r*C) = (1-tau)*cyclicReferenceScale p tau := by
    calc
      _ = r*(P*C) := by ring
      _ = _ := by rw [hscale]; change ((1-tau)/2)*(2*cyclicReferenceScale p tau) = _; ring
  change stationarityPair (cyclicReference p tau) i =
    P • (fun m : Fin 3 => if m=i then C else r*C)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases i <;> ext m <;> fin_cases m <;>
    norm_num [stationarityPair, stationarityTotal, cyclicReference, Fin.sum_univ_three,
      Pi.smul_apply, smul_eq_mul, h01, h02, h10, h12, h20, h21, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq] <;>
      (try rw [if_pos (show (2 : Fin 3) = ⟨2, by decide⟩ from rfl)]) <;> nlinarith only [hscale, hother]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
