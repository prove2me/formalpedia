-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_pair_weight_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:38:41.77828+00:00
-- url     : https://prove2.me/submissions/a1d157cf-4611-4b15-92f1-28bda771f3dd

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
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
import Theorems.hex_1e.hex_6e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_transposition_cost_bound
import Theorems.hex_61.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_vertex_cost_bound
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem inverse_power_antitone {x y s : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hs : 0 ≤ s) : (y ^ s)⁻¹ ≤ (x ^ s)⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx s)
    (Real.rpow_le_rpow hx.le hxy hs)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem inverse_pair_weight_le {p ell x y N T : ℝ} (hp : 2 < p)
    (_hell0 : 0 < ell) (hell1 : ell < 1) (hx : 0 < x) (hy : 0 < y)
    (hN : 0 < N) (hT : 0 < T) (hNT : N ≤ T)
    (hv : (x ^ (p - 1))⁻¹ + (y ^ (p - 1))⁻¹ ≤
      (2 - ell) / N ^ (p - 1) + ell / T ^ (p - 1))
    (ht : ((x ^ (p - 1))⁻¹ - (y ^ (p - 1))⁻¹) * (y ^ p - x ^ p) ≤
      ((2 - ell) / N ^ (p - 1) - ell / T ^ (p - 1)) * (T ^ p - N ^ p)) :
    (x ^ (p - 1))⁻¹ ≤ (2 - ell) / N ^ (p - 1) := by
  have hs : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hNs : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hN _
  have hTs : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT _
  have ha : (N ^ (p - 1))⁻¹ < (2 - ell) / N ^ (p - 1) := by
    have hA : (1 : ℝ) < 2 - ell := by linarith
    simpa only [one_div] using (div_lt_div_iff_of_pos_right hNs).mpr hA
  have hc : ell / T ^ (p - 1) < (T ^ (p - 1))⁻¹ := by
    simpa only [one_div] using (div_lt_div_iff_of_pos_right hTs).mpr hell1
  have hInv := inverse_power_antitone hN hNT hs.le
  have hac : 0 < (2 - ell) / N ^ (p - 1) - ell / T ^ (p - 1) := by
    linarith only [ha, hc, hInv]
  by_contra hbad
  have hb : (2 - ell) / N ^ (p - 1) < (x ^ (p - 1))⁻¹ := lt_of_not_ge hbad
  have hyb : (y ^ (p - 1))⁻¹ < ell / T ^ (p - 1) := by linarith only [hv, hb]
  have hxN : x < N := by
    by_contra h
    have hNx : N ≤ x := le_of_not_gt h
    have hh := inverse_power_antitone hN hNx hs.le
    exact (not_lt_of_ge hh) (ha.trans hb)
  have hTy : T < y := by
    by_contra h
    have hyT : y ≤ T := le_of_not_gt h
    have hh := inverse_power_antitone hy hyT hs.le
    exact (not_lt_of_ge hh) (hyb.trans hc)
  have hbeta : (2 - ell) / N ^ (p - 1) - ell / T ^ (p - 1) <
      (x ^ (p - 1))⁻¹ - (y ^ (p - 1))⁻¹ := by linarith only [hb, hyb]
  have hxpow := Real.rpow_lt_rpow hx.le hxN hp0
  have hypow := Real.rpow_lt_rpow hT.le hTy hp0
  have hNpow := Real.rpow_le_rpow hN.le hNT hp0.le
  have hgap : T ^ p - N ^ p < y ^ p - x ^ p := by linarith only [hxpow, hypow]
  have hgap0 : 0 < y ^ p - x ^ p := by linarith only [hgap, hNpow]
  have hprod := (mul_le_mul_of_nonneg_left hgap.le hac.le).trans_lt
    (mul_lt_mul_of_pos_right hbeta hgap0)
  exact (not_lt_of_ge ht) hprod
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- Each incident inverse pair weight is bounded by the original input coefficient. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell1 : ell < 1)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hn : ∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (k : Fin 3) :
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionNext k)) ^ (p - 1))⁻¹ ≤
      (2 - ell) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ (p - 1) ∧
    (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X (projectionPrev k)) ^ (p - 1))⁻¹ ≤
      (2 - ell) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X k) ^ (p - 1) := by
  have hv := rowForm_vertex_cost_bound hp hcost X heq hx hb hw k
  have ht := rowForm_transposition_cost_bound hp hcost X heq hx hb hw k
  constructor
  · exact inverse_pair_weight_le hp hell0 hell1 (hb _) (hb _) (hx k) hw (hn k) hv ht
  · apply inverse_pair_weight_le hp hell0 hell1 (hb (projectionPrev k))
      (hb (projectionNext k)) (hx k) hw (hn k)
    · simpa only [add_comm] using hv
    · convert ht using 1; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
