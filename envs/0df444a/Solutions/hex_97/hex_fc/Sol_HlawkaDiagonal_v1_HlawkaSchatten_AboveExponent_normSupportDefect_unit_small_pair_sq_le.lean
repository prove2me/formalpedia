-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_unit_small_pair_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:37:55.468589+00:00
-- url     : https://prove2.me/submissions/a26659f3-2bf4-40ef-a677-4dda93d934f1

import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_eb.hex_37.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairVectors
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
import Definitions.hex_73.hex_e6.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SkewSupport
import Definitions.hex_8a.hex_4a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_SmallPairUnitPhysical
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_48.hex_91.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_abs_rpow_eq_linear_add_powerRemainder
import Theorems.hex_a2.hex_43.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_contDiff_two_abs_rpow
import Theorems.hex_fd.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_normSlope_line
import Theorems.hex_65.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_nonneg
import Theorems.hex_3f.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_self
import Theorems.hex_a2.hex_22.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_taylor_one_integral
import Theorems.hex_10.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_normSlope_eq_unitGradient
import Theorems.hex_0d.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_pos
import Theorems.hex_0e.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_rpow
import Theorems.hex_ab.hex_a2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_pos_smul
import Theorems.hex_23.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairOffNorm_rpow
import Theorems.hex_da.hex_c5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_skewPowerRemainder_integral
import Theorems.hex_bb.hex_c4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_unit_pair_chart_data
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_e2.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerQuad_self
import Theorems.hex_42.hex_d5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerResidual_radial
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_8d.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_pos
import Theorems.hex_bc.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_root_pred

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The power sum is nonneg. -/
private theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- The power residual is nonneg. -/
private theorem powerResidual_nonneg (p : ℝ) (v h : ι → ℝ) (a : ℝ) : 0 ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerResidual p v h a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (v i)) (p - 2)) (sq_nonneg (h i - a * v i))
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem unit_pair_small_chart {p Q : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q < 1)
    (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0) (hTQ : pairOffNorm p v ≤ Q) :
    let b0 := largePairB p Q
    let x : Fin 2 → ℝ := ![v 1/v 0, v 2/v 0]
    0 < b0 ∧ b0 ≤ v 0 ∧ (∀ j, |x j| ≤ Q/b0) ∧ 1+_root_.HlawkaSchatten.DiagonalConstruction.powerSum p x ≤ b0^(-p) := by
  let b0 := largePairB p Q
  let x : Fin 2 → ℝ := ![v 1/v 0, v 2/v 0]
  have hb0 : 0 < b0 := largePairB_pos hp hQ hQ1
  have ht := pairOffNorm_rpow hp v
  have hd := unit_pair_chart_data hp v hv hb
  have hsum : (v 0)^p+|v 1|^p+|v 2|^p = 1 := by
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.powerSum, Fin.sum_univ_three, abs_of_pos hb] using hv
  have hbp : b0^p = 1-Q^p := largePairB_rpow hp hQ hQ1
  have hTpow := Real.rpow_le_rpow ht.1 hTQ hp.le
  have hble : b0 ≤ v 0 := by
    apply (Real.rpow_le_rpow_iff hb0.le hb.le hp).mp
    rw [hbp]
    linarith only [hTpow, ht.2, hsum]
  have hdiv : pairOffNorm p v/v 0 ≤ Q/b0 := by
    apply le_trans (div_le_div_of_nonneg_right hTQ hb.le)
    have hh := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hb0 hble) hQ.le
    simpa only [div_eq_mul_inv, one_mul] using hh
  have h1 : |v 1/v 0| ≤ Q/b0 := by
    rw [abs_div, abs_of_pos hb]
    exact (div_le_div_of_nonneg_right hd.2.2.1 hb.le).trans hdiv
  have h2 : |v 2/v 0| ≤ Q/b0 := by
    rw [abs_div, abs_of_pos hb]
    exact (div_le_div_of_nonneg_right hd.2.2.2 hb.le).trans hdiv
  have hgraph : 1+_root_.HlawkaSchatten.DiagonalConstruction.powerSum p x = (v 0)^(-p) := by
    have hxy : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p x = (|v 1|^p+|v 2|^p)/(v 0)^p := by
      change (∑ j : Fin 2, |x j|^p) = _
      rw [Fin.sum_univ_two]
      change |v 1/v 0|^p+|v 2/v 0|^p = _
      rw [abs_div, abs_div, abs_of_pos hb,
        Real.div_rpow (abs_nonneg _) hb.le, Real.div_rpow (abs_nonneg _) hb.le, ← add_div]
    rw [hxy, Real.rpow_neg hb.le]
    field_simp [(Real.rpow_pos_of_pos hb p).ne']
    nlinarith only [hsum]
  refine ⟨hb0, hble, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact h1
    · exact h2
  · rw [hgraph]
    exact Real.rpow_le_rpow_of_nonpos hb0 hble (by linarith only [hp])
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
private theorem powerPair_sq_le_powerSum_mul_powerQuad {p : ℝ} (hp : 2 < p)
    (t w : Fin 2 → ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.powerPair p t w ^ 2 ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t * _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w := by
  by_cases ht : t = 0
  · subst t
    simp [_root_.HlawkaSchatten.DiagonalConstruction.powerPair, _root_.HlawkaSchatten.DiagonalConstruction.powerSum, _root_.HlawkaSchatten.DiagonalConstruction.powerQuad, show p - 2 ≠ 0 by linarith,
      show p ≠ 0 by linarith]
  have hS := powerSum_pos (by linarith : 0 < p) ht
  have h := powerResidual_nonneg p t w (_root_.HlawkaSchatten.DiagonalConstruction.radialCoefficient p t w)
  rw [powerResidual_radial hp t w ht] at h
  have hm := mul_nonneg hS.le h
  have he : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t * (_root_.HlawkaSchatten.DiagonalConstruction.powerPair p t w ^ 2 / _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t) =
      _root_.HlawkaSchatten.DiagonalConstruction.powerPair p t w ^ 2 := mul_div_cancel₀ _ hS.ne'
  nlinarith only [hm, he]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
/-- The graph Hessian lies between the two exact powers of its power sum. -/
private theorem normHessian_graph_bounds {p : ℝ} (hp : 2 < p) (t w : Fin 2 → ℝ) :
    (p - 1) * (1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t) ^ (1 / p - 2) * _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w ≤
        _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] ∧
      _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] ≤
        (p - 1) * (1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t) ^ (1 / p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w := by
  let S := 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t
  let Q := _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w
  let P := _root_.HlawkaSchatten.DiagonalConstruction.powerPair p t w
  have hS : 0 < S := by dsimp [S]; linarith [powerSum_nonneg p t]
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hcs : P ^ 2 ≤ (S - 1) * Q := by
    simpa [S, P, Q] using powerPair_sq_le_powerSum_mul_powerQuad hp t w
  have hv : (![1, t 0, t 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hs : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (![1, t 0, t 1] : Fin 3 → ℝ) = S := by
    simp [_root_.HlawkaSchatten.DiagonalConstruction.powerSum, S, Fin.sum_univ_three, Fin.sum_univ_two]
    <;> ring
  have hq : _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] = Q := by
    simp [_root_.HlawkaSchatten.DiagonalConstruction.powerQuad, Q, Fin.sum_univ_three, Fin.sum_univ_two]
  have hpair : _root_.HlawkaSchatten.DiagonalConstruction.powerPair p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] = P := by
    simp [_root_.HlawkaSchatten.DiagonalConstruction.powerPair, P, Fin.sum_univ_three, Fin.sum_univ_two]
  have he : _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] =
      (p - 1) * S ^ (1 / p - 1) * (Q - P ^ 2 / S) := by
    rw [_root_.HlawkaSchatten.DiagonalConstruction.normHessian, powerResidual_radial hp _ _ hv, hs, hq, hpair]
  have hlo : Q / S ≤ Q - P ^ 2 / S := by
    apply (div_le_iff₀ hS).2
    have hcancel : (P ^ 2 / S) * S = P ^ 2 := div_mul_cancel₀ _ hS.ne'
    nlinarith only [hcs, hcancel]
  have hhi : Q - P ^ 2 / S ≤ Q := sub_le_self _ (div_nonneg (sq_nonneg _) hS.le)
  have hcoef : 0 ≤ (p - 1) * S ^ (1 / p - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hS.le _)
  have hpow : S ^ (1 / p - 2) = S ^ (1 / p - 1) / S := by
    rw [show 1 / p - 2 = (1 / p - 1) - 1 by ring, Real.rpow_sub hS, Real.rpow_one]
  rw [he]
  constructor
  · have hh := mul_le_mul_of_nonneg_left hlo hcoef
    rw [hpow]
    convert! hh using 1 <;> ring
  · exact mul_le_mul_of_nonneg_left hhi hcoef
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
/-- The upper graph Hessian is bounded by the off-axis power quadratic. -/
private theorem normHessian_graph_upper {p : ℝ} (hp : 2 < p) (t w : Fin 2 → ℝ) :
    _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] ≤
      (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w := by
  have h := (normHessian_graph_bounds hp t w).2
  have hpow : (1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t) ^ (1 / p - 1) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · linarith [powerSum_nonneg p t]
    · have hdiv : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
  have hQ : 0 ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ p - 1)) hQ
  exact h.trans (by simpa using hm)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
/-- A norm bound on the graph gives the precise small-pair lower prefactor. -/
private theorem normHessian_graph_lower {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (t w : Fin 2 → ℝ) (hS : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t ≤ b ^ (-p)) :
    b ^ (2 * p - 1) * ((p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w) ≤
      _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (![1, t 0, t 1] : Fin 3 → ℝ) ![0, w 0, w 1] := by
  have hSpos : 0 < 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t := by linarith [powerSum_nonneg p t]
  have hexp : 1 / p - 2 ≤ 0 := by
    have hdiv : (1 : ℝ) / p < 1 := (div_lt_one (by linarith)).2 (by linarith)
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hSpos hS hexp
  rw [← Real.rpow_mul hb.le] at hpow
  have he : -p * (1 / p - 2) = 2 * p - 1 := by field_simp; ring
  rw [he] at hpow
  have hQ : 0 ≤ _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_right hpow (mul_nonneg (by linarith : 0 ≤ p - 1) hQ)
  calc
    _ ≤ (p - 1) * (1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p t) ^ (1 / p - 2) * _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p t w := by
      convert! hh using 1 <;> ring
    _ ≤ _ := (normHessian_graph_bounds hp t w).1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
open scoped ContDiff
/-- The full graph norm Taylor formula, with no regularity premise. -/
private theorem lpNorm_graph_taylor {p : ℝ} (hp : 2 < p)
    (v h : Fin 3 → ℝ) (hv0 : v 0 = 1) (hh0 : h 0 = 0) :
    _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + h) - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v - _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h =
      ∫ t in (0 : ℝ)..1, (1 - t) * _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h := by
  let f : ℝ → ℝ := fun t => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + t • h)
  have hne (t : ℝ) : v + t • h ≠ 0 := by
    intro he
    have he0 := congrFun he 0
    simpa [hv0, hh0] using he0
  have hS : ContDiff ℝ 2 (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (v + t • h)) := by
    unfold _root_.HlawkaSchatten.DiagonalConstruction.powerSum
    apply ContDiff.sum
    intro i _hi
    have ha : ContDiff ℝ 2 (fun t : ℝ => v i + t * h i) := by fun_prop
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def] using
      (contDiff_two_abs_rpow hp).comp ha
  have hf : ContDiff ℝ 2 f := by
    apply hS.rpow_const_of_ne
    intro t
    exact (powerSum_pos (by linarith : 0 < p) (hne t)).ne'
  have hd : deriv f = fun t => _root_.HlawkaSchatten.DiagonalConstruction.normSlope p (v + t • h) h := by
    funext t
    exact (HlawkaSchatten.DiagonalConstruction.hasDerivAt_lpNorm_line
      (by linarith : 1 < p) v h t (hne t)).deriv
  have hd2 : deriv (deriv f) = fun t => _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h := by
    rw [hd]
    funext t
    exact (Calculus.hasDerivAt_normSlope_line hp v h t (hne t)).deriv
  have ht := taylor_one_integral hf
  rw [hd2, hd] at ht
  have hf0 : f 0 = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by simp [f]
  have hf1 : f 1 = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + h) := by simp [f]
  rw [hf0, hf1] at ht
  simp only [zero_smul, add_zero] at ht
  linarith only [ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
open scoped ContDiff
/-- The graph Hessian in the exact Taylor formula is continuously integrable. -/
private theorem continuous_graph_normHessian {p : ℝ} (hp : 2 < p)
    (v h : Fin 3 → ℝ) (hv0 : v 0 = 1) (hh0 : h 0 = 0) :
    Continuous (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h) := by
  have hS : Continuous (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (v + t • h)) := by
    unfold _root_.HlawkaSchatten.DiagonalConstruction.powerSum
    apply continuous_finset_sum
    intro i _
    change Continuous (fun t : ℝ => |v i + t * h i| ^ p)
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
      (continuous_const.add (continuous_id.mul continuous_const)).abs)
  have hSpos (t : ℝ) : 0 < _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (v + t • h) := by
    apply powerSum_pos (by linarith : 0 < p)
    intro he
    have he0 := congrFun he 0
    simpa [hv0, hh0] using he0
  have hQ : Continuous (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p (v + t • h) h) := by
    unfold _root_.HlawkaSchatten.DiagonalConstruction.powerQuad
    apply continuous_finset_sum
    intro i _
    change Continuous (fun t : ℝ => |v i + t * h i| ^ (p - 2) * h i ^ 2)
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ (p - 2))).comp
      (continuous_const.add (continuous_id.mul continuous_const)).abs).mul continuous_const
  have hP : Continuous (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.powerPair p (v + t • h) h) := by
    unfold _root_.HlawkaSchatten.DiagonalConstruction.powerPair
    apply continuous_finset_sum
    intro i _
    change Continuous (fun t : ℝ => |v i + t * h i| ^ (p - 2) * (v i + t * h i) * h i)
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ (p - 2))).comp
      (continuous_const.add (continuous_id.mul continuous_const)).abs).mul (continuous_const.add (continuous_id.mul continuous_const)) |>.mul continuous_const
  have he (t : ℝ) : _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h =
      (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (v + t • h) ^ (1 / p - 1) *
        (_root_.HlawkaSchatten.DiagonalConstruction.powerQuad p (v + t • h) h - _root_.HlawkaSchatten.DiagonalConstruction.powerPair p (v + t • h) h ^ 2 /
          _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (v + t • h)) := by
    rw [_root_.HlawkaSchatten.DiagonalConstruction.normHessian, powerResidual_radial hp]
    intro hz
    have hz0 := congrFun hz 0
    simpa [hv0, hh0] using hz0
  simp_rw [he]
  exact (continuous_const.mul (hS.rpow_const fun t => Or.inl (hSpos t).ne')).mul
    (hQ.sub ((hP.pow 2).div hS fun t => (hSpos t).ne'))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_remainder_scale {p c : ℝ} (hp : 2 < p) (hc : 0 ≤ c)
    (x y : ℝ) : powerRemainder p (c * x) (c * y) = c ^ (p - 2) * powerRemainder p x y := by
  unfold powerRemainder
  calc
    _ = (p - 1) * ∫ t in (0 : ℝ)..1,
        c ^ (p - 2) * ((1 - t) * |y + t * (x - y)| ^ (p - 2)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro t _ht
      dsimp only
      rw [show c * y + t * (c * x - c * y) = c * (y + t * (x - y)) by ring,
        abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_remainder_mono {p a b y : ℝ} (hp : 2 < p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : 0 ≤ y) :
    powerRemainder p a y ≤ powerRemainder p b y := by
  have hi (z : ℝ) : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |y + t * (z - y)| ^ (p - 2)) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi a) (hi b)
  intro t ht
  have ha' : 0 ≤ y + t * (a - y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hy, mul_nonneg ht.1 ha]
  have hb' : 0 ≤ y + t * (b - y) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hy,
      mul_nonneg ht.1 (le_trans ha hab)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  rw [abs_of_nonneg ha', abs_of_nonneg hb']
  apply Real.rpow_le_rpow ha' _ (by linarith)
  nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hab)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_rpow_mul_one {y a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) :
    y ^ a * y = y ^ (a + 1) := by
  by_cases hy0 : y = 0
  · simp only [hy0, Real.zero_rpow ha.ne', zero_mul,
      Real.zero_rpow (show a + 1 ≠ 0 by linarith)]
  · have hyP : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    calc
      _ = y ^ a * y ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := (Real.rpow_add hyP a 1).symm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_negative_forward {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 + y) ^ 2 * powerRemainder p (-y) 1 = y ^ p + (p - 1) + p * y := by
  have h := abs_rpow_eq_linear_add_powerRemainder hp (-y) 1
  simp only [abs_neg, abs_of_nonneg hy, abs_one, Real.one_rpow, one_mul] at h
  nlinarith only [h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_negative_reverse {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 + y) ^ 2 * powerRemainder p 1 (-y) =
      1 + p * y ^ (p - 1) + (p - 1) * y ^ p := by
  have hy1 : y ^ (p - 2) * y = y ^ (p - 1) := by
    convert! small_rpow_mul_one hy (show 0 < p - 2 by linarith) using 1 <;> congr 1 <;> ring
  have hy2 : y ^ (p - 1) * y = y ^ p := by
    convert! small_rpow_mul_one hy (show 0 < p - 1 by linarith) using 1 <;> congr 1 <;> ring
  have h := abs_rpow_eq_linear_add_powerRemainder hp 1 (-y)
  simp only [abs_one, abs_neg, abs_of_nonneg hy, Real.one_rpow] at h
  have hlin : p * (y ^ (p - 2) * -y) * (1 - -y) =
      -p * y ^ (p - 1) - p * y ^ p := by
    have he : y ^ (p - 2) * -y = -(y ^ (p - 1)) := by nlinarith only [hy1]
    rw [he]
    calc
      _ = -p * y ^ (p - 1) - p * (y ^ (p - 1) * y) := by ring
      _ = _ := by rw [hy2]
  rw [hlin] at h
  nlinarith only [h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_negative_forward_le {p y : ℝ} (hp : 2 < p)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) : powerRemainder p (-y) 1 ≤ (p - 1) / p := by
  have hp0 : 0 < p := by linarith
  have hyp : y ^ p ≤ y ^ 2 := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_ge' hy hy1 (by norm_num : (0 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) ≤ p)
  have hnum : y ^ p + (p - 1) + p * y ≤ (p - 1) * (1 + y) ^ 2 := by
    nlinarith only [hyp, mul_nonneg (show 0 ≤ p - 2 by linarith) hy,
      mul_nonneg (show 0 ≤ p - 2 by linarith) (sq_nonneg y)]
  have hd : 0 < p * (1 + y) ^ 2 := mul_pos hp0 (sq_pos_of_pos (by linarith))
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [small_negative_forward hp hy]
  have he : p * (1 + y) ^ 2 * ((p - 1) / p) = (p - 1) * (1 + y) ^ 2 := by
    field_simp [hp0.ne'] <;> ring
  rw [he]
  exact hnum
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_negative_reverse_low {p y : ℝ} (hp : 2 < p)
    (hpU : p ≤ 17 / 5) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (7 / 4 : ℝ) * p * powerRemainder p 1 (-y) := by
  have hN : 0 ≤ (p - 1) * y ^ p :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hy _)
  have hnum : (1 + y) ^ 2 ≤
      (7 / 4 : ℝ) * (1 + p * y ^ (p - 1) + (p - 1) * y ^ p) := by
    by_cases hp3 : p ≤ 3
    · have hyP : y ^ 2 ≤ y ^ (p - 1) := by
        simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_ge' hy hy1
            (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ 2 by linarith)
      have hpy : 2 * y ^ 2 ≤ p * y ^ (p - 1) := by
        calc
          _ ≤ p * y ^ 2 := mul_le_mul_of_nonneg_right hp.le (sq_nonneg y)
          _ ≤ _ := mul_le_mul_of_nonneg_left hyP (by linarith)
      nlinarith only [hpy, hN, sq_nonneg (y - 2 / 5)]
    · have hyP : y ^ 3 ≤ y ^ (p - 1) := by
        simpa only [Real.rpow_ofNat] using
          Real.rpow_le_rpow_of_exponent_ge' hy hy1
            (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ (3 : ℝ) by linarith)
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy _
      have hpy : (16 / 7 : ℝ) * y ^ 3 ≤ p * y ^ (p - 1) := by
        calc
          _ ≤ p * y ^ 3 := mul_le_mul_of_nonneg_right (by linarith : (16 / 7 : ℝ) ≤ p) hy3
          _ ≤ _ := mul_le_mul_of_nonneg_left hyP (by linarith)
      have hpoly : 0 ≤ (2 * y - 1) ^ 2 * (3 + 4 * y) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith only [hpy, hN, hpoly]
  have he := small_negative_reverse hp hy
  have hd : 0 < (1 + y) ^ 2 := sq_pos_of_pos (by linarith)
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [he, hnum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_negative_reverse_high {p y : ℝ} (hp : 2 < p)
    (hpL : 17 / 5 ≤ p) (hpU : p ≤ 17 / 4) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ (17 / 8 : ℝ) * p * powerRemainder p 1 (-y) := by
  have hN : 0 ≤ (p - 1) * y ^ p :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hy _)
  have hyP : y ^ 4 ≤ y ^ (p - 1) := by
    simpa only [Real.rpow_ofNat] using
      Real.rpow_le_rpow_of_exponent_ge' hy hy1
        (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ (4 : ℝ) by linarith)
  have hpy : (34 / 5 : ℝ) * y ^ 4 ≤ (17 / 8 : ℝ) * p * y ^ (p - 1) := by
    calc
      _ ≤ (17 / 8 : ℝ) * p * y ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy 4)
      _ ≤ _ := mul_le_mul_of_nonneg_left hyP (by nlinarith only [hpL])
  have hpoly : (1 + y) ^ 2 ≤ 2 + (34 / 5 : ℝ) * y ^ 4 := by
    by_cases hyS : y ≤ 3 / 5
    · have hs : 4 / 25 ≤ (1 - y) ^ 2 := by nlinarith only [hyS, sq_nonneg (y - 3 / 5)]
      have hq : -(5 / 34 : ℝ) ≤ (34 / 5 : ℝ) * y ^ 4 - 2 * y ^ 2 := by
        nlinarith only [sq_nonneg (y ^ 2 - 5 / 34)]
      nlinarith only [hs, hq]
    · have hs : 9 / 25 ≤ y ^ 2 := by nlinarith only [hy, hyS, sq_nonneg (y - 3 / 5)]
      have hq : 0 ≤ ((34 / 5 : ℝ) * y ^ 2 - 2) * y ^ 2 :=
        mul_nonneg (by nlinarith only [hs]) (sq_nonneg y)
      nlinarith only [hq, sq_nonneg (1 - y)]
  have hnum : (1 + y) ^ 2 ≤
      (17 / 8 : ℝ) * (1 + p * y ^ (p - 1) + (p - 1) * y ^ p) := by
    nlinarith only [hpoly, hpy, hN]
  have he := small_negative_reverse hp hy
  have hd : 0 < (1 + y) ^ 2 := sq_pos_of_pos (by linarith)
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [he, hnum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_negative_unit_ratio {p y c : ℝ} (hp : 2 < p)
    (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hrev : 1 ≤ c * p * powerRemainder p 1 (-y)) :
    (powerRemainder p (-y) 1) ^ 2 ≤
      (c * (p - 1) ^ 2 / p) * powerRemainder p 1 (-y) := by
  have hp0 : 0 < p := by linarith
  have hf := small_negative_forward_le hp hy hy1
  have hf0 := powerRemainder_nonneg (show 1 ≤ p by linarith) (-y) 1
  have ha : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hsq : (powerRemainder p (-y) 1) ^ 2 ≤ ((p - 1) / p) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg ha hf0)]
  have hm := mul_le_mul_of_nonneg_left hrev (sq_nonneg ((p - 1) / p))
  have he : ((p - 1) / p) ^ 2 * (c * p * powerRemainder p 1 (-y)) =
      (c * (p - 1) ^ 2 / p) * powerRemainder p 1 (-y) := by
    field_simp [hp0.ne'] <;> ring
  calc
    _ ≤ ((p - 1) / p) ^ 2 := hsq
    _ ≤ ((p - 1) / p) ^ 2 * (c * p * powerRemainder p 1 (-y)) := by
      simpa only [mul_one] using hm
    _ = _ := he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_rpow_tangent {a m z : ℝ} (ha : 1 ≤ a) (hm : 0 < m) (hz : 0 ≤ z) :
    m ^ a + a * m ^ (a - 1) * (z - m) ≤ z ^ a := by
  have hzm : 0 ≤ z / m := div_nonneg hz hm.le
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ z / m - 1 by linarith) ha
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le a)
  rw [show 1 + (z / m - 1) = z / m by ring] at hh
  have he : m ^ a * (z / m) ^ a = z ^ a := by
    rw [← Real.mul_rpow hm.le hzm]
    congr 1
    field_simp [hm.ne']
  calc
    _ = m ^ a * (1 + a * (z / m - 1)) := by
      rw [Real.rpow_sub hm a 1, Real.rpow_one]
      field_simp [hm.ne'] <;> ring
    _ ≤ m ^ a * (z / m) ^ a := hh
    _ = _ := he
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_rpow_concave_tangent {a m z : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hm : 0 < m) (hz : 0 ≤ z) :
    z ^ a ≤ m ^ a + a * m ^ (a - 1) * (z - m) := by
  have hzm : 0 ≤ z / m := div_nonneg hz hm.le
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ z / m - 1 by linarith) ha0 ha1
  have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hm.le a)
  rw [show 1 + (z / m - 1) = z / m by ring] at hh
  have he : m ^ a * (z / m) ^ a = z ^ a := by
    rw [← Real.mul_rpow hm.le hzm]
    congr 1
    field_simp [hm.ne']
  calc
    _ = m ^ a * (z / m) ^ a := he.symm
    _ ≤ m ^ a * (1 + a * (z / m - 1)) := hh
    _ = _ := by
      rw [Real.rpow_sub hm a 1, Real.rpow_one]
      field_simp [hm.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_positive_forward {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 - y) ^ 2 * powerRemainder p y 1 = y ^ p + (p - 1) - p * y := by
  have h := abs_rpow_eq_linear_add_powerRemainder hp y 1
  simp only [abs_of_nonneg hy, abs_one, Real.one_rpow, one_mul] at h
  nlinarith only [h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_positive_reverse {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    p * (1 - y) ^ 2 * powerRemainder p 1 y =
      1 - p * y ^ (p - 1) + (p - 1) * y ^ p := by
  have hy1 : y ^ (p - 2) * y = y ^ (p - 1) := by
    convert! small_rpow_mul_one hy (show 0 < p - 2 by linarith) using 1 <;> congr 1 <;> ring
  have hy2 : y ^ (p - 1) * y = y ^ p := by
    convert! small_rpow_mul_one hy (show 0 < p - 1 by linarith) using 1 <;> congr 1 <;> ring
  have h := abs_rpow_eq_linear_add_powerRemainder hp 1 y
  simp only [abs_one, abs_of_nonneg hy, Real.one_rpow] at h
  have he : p * (y ^ (p - 2) * y) * (1 - y) =
      p * y ^ (p - 1) - p * y ^ p := by
    rw [hy1, ← hy2]
    ring
  rw [he] at h
  nlinarith only [h]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_positive_unit_reverse_comparison {p y : ℝ}
    (hp : 2 < p) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    powerRemainder p y 1 ≤ (p - 1) * powerRemainder p 1 y := by
  by_cases hyE : y = 1
  · subst y
    rw [powerRemainder_self]
    simp only [abs_one, Real.one_rpow, mul_one]
    nlinarith only [mul_nonneg (show 0 ≤ p - 2 by linarith) (show 0 ≤ p - 1 by linarith)]
  have hlt : y < 1 := lt_of_le_of_ne hy1 hyE
  have hp0 : 0 < p := by linarith
  have ht : y ^ (p - 1) + (p - 1) * y ^ (p - 2) * (1 - y) ≤ 1 := by
    by_cases hy0 : y = 0
    · simp only [hy0, Real.zero_rpow (show p - 1 ≠ 0 by linarith),
        Real.zero_rpow (show p - 2 ≠ 0 by linarith), mul_zero, zero_mul, zero_add]
      norm_num
    · have ht := small_rpow_tangent (show 1 ≤ p - 1 by linarith)
        (lt_of_le_of_ne hy (Ne.symm hy0)) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [Real.one_rpow, show p - 1 - 1 = p - 2 by ring] using ht
  have hyP1 : y ^ (p - 2) * y = y ^ (p - 1) := by
    convert! small_rpow_mul_one hy (show 0 < p - 2 by linarith) using 1 <;> congr 1 <;> ring
  have hyP2 : y ^ (p - 1) * y = y ^ p := by
    convert! small_rpow_mul_one hy (show 0 < p - 1 by linarith) using 1 <;> congr 1 <;> ring
  have he : p * (1 - y) ^ 2 *
      ((p - 1) * powerRemainder p 1 y - powerRemainder p y 1) =
      p * y * (1 - (y ^ (p - 1) + (p - 1) * y ^ (p - 2) * (1 - y))) := by
    calc
      _ = (p - 1) * (p * (1 - y) ^ 2 * powerRemainder p 1 y) -
          p * (1 - y) ^ 2 * powerRemainder p y 1 := by ring
      _ = _ := by
        rw [small_positive_forward hp hy, small_positive_reverse hp hy, ← hyP2, ← hyP1]
        ring
  have hn : 0 ≤ p * (1 - y) ^ 2 *
      ((p - 1) * powerRemainder p 1 y - powerRemainder p y 1) := by
    rw [he]
    exact mul_nonneg (mul_nonneg hp0.le hy) (sub_nonneg.mpr ht)
  have hd : 0 < p * (1 - y) ^ 2 := mul_pos hp0 (sq_pos_of_pos (by linarith))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hd)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_positive_unit_ratio {p y c : ℝ} (hp : 2 < p)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hc : p / 2 ≤ c) :
    (powerRemainder p y 1) ^ 2 ≤
      (c * (p - 1) ^ 2 / p) * powerRemainder p 1 y := by
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ p - 1 := by linarith
  have hf0 := powerRemainder_nonneg (show 1 ≤ p by linarith) y 1
  have hr0 := powerRemainder_nonneg (show 1 ≤ p by linarith) 1 y
  have h1 := small_positive_unit_reverse_comparison hp hy hy1
  have h2 := small_remainder_mono hp hy hy1 (by norm_num : (0 : ℝ) ≤ 1)
  rw [powerRemainder_self] at h2
  simp only [abs_one, Real.one_rpow, mul_one] at h2
  have hsq : (powerRemainder p y 1) ^ 2 ≤
      ((p - 1) / 2) * ((p - 1) * powerRemainder p 1 y) := by
    calc
      _ ≤ ((p - 1) / 2) * powerRemainder p y 1 :=
        by simpa only [pow_two] using mul_le_mul_of_nonneg_right h2 hf0
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hcoef : (p - 1) ^ 2 / 2 ≤ c * (p - 1) ^ 2 / p := by
    apply (le_div_iff₀ hp0).mpr
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (p - 1))
    nlinarith only [hh]
  calc
    _ ≤ ((p - 1) / 2) * ((p - 1) * powerRemainder p 1 y) := hsq
    _ = ((p - 1) ^ 2 / 2) * powerRemainder p 1 y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hr0
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_inner_unit_ratio {p u : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4)
    (hu : |u| ≤ 1) :
    (powerRemainder p u 1) ^ 2 ≤
      ((if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * (p - 1) ^ 2 / p) *
        powerRemainder p 1 u := by
  by_cases hu0 : 0 ≤ u
  · apply small_positive_unit_ratio hp hu0 (le_trans (le_abs_self u) hu)
    split_ifs with hpL <;> linarith
  · have hy : 0 ≤ -u := by linarith
    have hy1 : -u ≤ 1 := by linarith [neg_le_abs u]
    have hr : 1 ≤ (if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * p *
        powerRemainder p 1 (-(-u)) := by
      split_ifs with hpL
      · exact small_negative_reverse_low hp hpL hy hy1
      · exact small_negative_reverse_high hp (by linarith) hpU hy hy1
    simpa only [neg_neg] using small_negative_unit_ratio hp hy hy1 hr
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_inner_ratio {p r x : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4)
    (hr : 0 ≤ r) (hx : |x| ≤ r) :
    (powerRemainder p x r) ^ 2 ≤
      ((if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * (p - 1) ^ 2 * r ^ (p - 2) / p) *
        powerRemainder p r x := by
  by_cases hr0 : r = 0
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by simpa only [hr0] using hx) (abs_nonneg x))
    subst r
    subst x
    simp only [powerRemainder_self, abs_zero, Real.zero_rpow (show p - 2 ≠ 0 by linarith),
      mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
    exact le_refl _
  have hrP : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  let u : ℝ := x / r
  have hu : |u| ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_nonneg hr]
    exact (div_le_one hrP).mpr hx
  have hru : r * u = x := by dsimp [u]; field_simp [hr0]
  have hf : powerRemainder p x r = r ^ (p - 2) * powerRemainder p u 1 := by
    simpa only [hru, mul_one] using small_remainder_scale hp hr u 1
  have hb : powerRemainder p r x = r ^ (p - 2) * powerRemainder p 1 u := by
    simpa only [hru, mul_one] using small_remainder_scale hp hr 1 u
  have hunit := small_inner_unit_ratio hp hpU hu
  rw [hf, hb]
  calc
    _ = (r ^ (p - 2)) ^ 2 * (powerRemainder p u 1) ^ 2 := by ring
    _ ≤ (r ^ (p - 2)) ^ 2 *
        (((if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) * (p - 1) ^ 2 / p) *
          powerRemainder p 1 u) := mul_le_mul_of_nonneg_left hunit (sq_nonneg _)
    _ = _ := by ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_weighted_affine_integral (r q A B : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * (A + B * (r + t * (q - r)))) =
      A / 2 + B * (2 * r + q) / 6 := by
  have he : (fun t : ℝ => (1 - t) * (A + B * (r + t * (q - r)))) =
      (fun t => (A + B * r) + (-A + B * q - 2 * B * r) * t + (B * r - B * q) * t ^ 2) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_add
    (f := fun t : ℝ => (A + B * r) + (-A + B * q - 2 * B * r) * t)
    (g := fun t : ℝ => (B * r - B * q) * t ^ 2)
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add
      (f := fun _ : ℝ => A + B * r)
      (g := fun t : ℝ => (-A + B * q - 2 * B * r) * t)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    _root_.integral_id, _root_.integral_pow]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_pow (by decide : (3 : ℕ) ≠ 0)]
  norm_num
  <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_remainder_abs_le {p r q x : ℝ} (hp : 2 < p)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hx : |x| ≤ q) :
    powerRemainder p x r ≤ powerRemainder p q r := by
  have hi (z : ℝ) : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |r + t * (z - r)| ^ (p - 2)) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  unfold powerRemainder
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ p - 1)
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) (hi x) (hi q)
  intro t ht
  have hc : 0 ≤ r + t * (q - r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hq]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  rw [abs_of_nonneg hc]
  calc
    |r + t * (x - r)| = |(1 - t) * r + t * x| := by congr 1; ring
    _ ≤ |(1 - t) * r| + |t * x| := abs_add_le _ _
    _ = (1 - t) * r + t * |x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2),
        abs_of_nonneg hr, abs_of_nonneg ht.1]
    _ ≤ r + t * (q - r) := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hx)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_remainder_jensen {p r q : ℝ} (hp : 2 < p) (hp3 : p ≤ 3)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    powerRemainder p q r ≤ (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2) := by
  let m : ℝ := (2 * r + q) / 3
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  by_cases hmZ : m = 0
  · have hrZ : r = 0 := by dsimp [m] at hmZ; linarith
    have hqZ : q = 0 := by dsimp [m] at hmZ; linarith
    subst r
    subst q
    simp only [powerRemainder_self, abs_zero, zero_mul, add_zero, zero_div,
      Real.zero_rpow (show p - 2 ≠ 0 by linarith), mul_zero, le_refl]
  have hm : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmZ)
  let A : ℝ := m ^ (p - 2) - (p - 2) * m ^ (p - 2 - 1) * m
  let B : ℝ := (p - 2) * m ^ (p - 2 - 1)
  have hi : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |r + t * (q - r)| ^ (p - 2)) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  have hj : IntervalIntegrable
      (fun t : ℝ => (1 - t) * (A + B * (r + t * (q - r)))) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul
      (continuous_const.add (continuous_const.mul
        (continuous_const.add (continuous_id.mul continuous_const))))).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi hj
    (fun t ht => by
      have hz : 0 ≤ r + t * (q - r) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hq]
      have htangent := small_rpow_concave_tangent (show 0 ≤ p - 2 by linarith)
        (show p - 2 ≤ 1 by linarith) hm hz
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
      rw [abs_of_nonneg hz]
      convert! htangent using 1 <;> dsimp [A, B] <;> ring)
  rw [small_weighted_affine_integral] at hh
  unfold powerRemainder
  have hmean : 2 * r + q = 3 * m := by dsimp [m]; ring
  have he : A / 2 + B * (2 * r + q) / 6 = m ^ (p - 2) / 2 := by
    rw [hmean]
    dsimp [A, B]
    ring
  rw [he] at hh
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ p - 1 by linarith)
  change (p - 1) * _ ≤ (p - 1) / 2 * m ^ (p - 2)
  nlinarith only [hf]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_remainder_chord {p r q : ℝ} (hp : 3 ≤ p)
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    powerRemainder p q r ≤ (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)) := by
  let A : ℝ := r ^ (p - 2)
  let B : ℝ := q ^ (p - 2) - r ^ (p - 2)
  have hi : IntervalIntegrable
      (fun t : ℝ => (1 - t) * |r + t * (q - r)| ^ (p - 2)) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))).intervalIntegrable _ _
  have hj : IntervalIntegrable
      (fun t : ℝ => (1 - t) * (A + B * t)) MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul
      (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi hj
    (fun t ht => by
      have hz : 0 ≤ r + t * (q - r) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr, mul_nonneg ht.1 hq]
      have hc := (convexOn_rpow (show 1 ≤ p - 2 by linarith)).2 hr hq
        (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
      rw [abs_of_nonneg hz]
      change ((1 - t) * r + t * q) ^ (p - 2) ≤
        (1 - t) * r ^ (p - 2) + t * q ^ (p - 2) at hc
      rw [show (1 - t) * r + t * q = r + t * (q - r) by ring] at hc
      convert! hc using 1 <;> dsimp [A, B] <;> ring)
  have he : (∫ t in (0 : ℝ)..1, (1 - t) * (A + B * t)) = A / 2 + B / 6 := by
    simpa only [zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_add] using
      small_weighted_affine_integral 0 1 A B
  rw [he] at hh
  unfold powerRemainder
  have hf := mul_le_mul_of_nonneg_left hh (show 0 ≤ p - 1 by linarith)
  dsimp [A, B] at hf
  nlinarith only [hf]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
private theorem small_remainder_exterior {p r x : ℝ} (hp : 2 < p)
    (hr : 0 ≤ r) (hx : r ≤ |x|) :
    powerRemainder p x r ≤ powerRemainder p r x := by
  let f : ℝ → ℝ := fun t => (1 - 2 * t) * |r + t * (x - r)| ^ (p - 2)
  have hf : Continuous f :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr (by linarith)))
  have hflip : (∫ t in (1 / 2 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..(1 / 2), f (1 - t) := by
    symm
    convert! intervalIntegral.integral_comp_sub_left f (a := (0 : ℝ)) (b := 1 / 2) 1 using 1 <;> norm_num
  have hpair : (∫ t in (0 : ℝ)..1, f t) =
      ∫ t in (0 : ℝ)..(1 / 2), f t + f (1 - t) := by
    rw [intervalIntegral.integral_add (f := f) (g := fun t : ℝ => f (1 - t))
      (hf.intervalIntegrable _ _)
      ((hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _), ← hflip,
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
  have hx2 : r ^ 2 ≤ x ^ 2 := by
    have hh := (sq_le_sq₀ hr (abs_nonneg x)).mpr hx
    simpa only [sq_abs] using hh
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : f t + f (1 - t) ≤ 0 := by
    have hsq : (r + t * (x - r)) ^ 2 ≤ (r + (1 - t) * (x - r)) ^ 2 := by
      have h := mul_nonneg (show 0 ≤ 1 - 2 * t by linarith [ht.2]) (sub_nonneg.mpr hx2)
      nlinarith only [h]
    have habs : |r + t * (x - r)| ≤ |r + (1 - t) * (x - r)| := by
      apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      simpa only [sq_abs] using hsq
    have hh := Real.rpow_le_rpow (abs_nonneg _) habs (show 0 ≤ p - 2 by linarith)
    have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - 2 * t by linarith [ht.2])
      (sub_nonpos.mpr hh)
    dsimp [f]
    nlinarith only [hmul]
  have hi : (∫ t in (0 : ℝ)..(1 / 2), f t + f (1 - t)) ≤ 0 := by
    have hneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun t ht => neg_nonneg.mpr (hpoint t ht))
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  have hs : skewPowerRemainder p 1 x r ≤ 0 := by
    rw [skewPowerRemainder_integral hp, show 1 + (1 : ℝ) = 2 by norm_num]
    change (p - 1) * (∫ t in (0 : ℝ)..1, f t) ≤ 0
    rw [hpair]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hi
  unfold skewPowerRemainder at hs
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Calculus Set
/-- Original signed small-pair ratio, including all zero/diagonal cases and closed joins. -/
private theorem powerRemainder_small_pair_ratio {p r q x : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hx : |x| ≤ q) :
    (powerRemainder p x r) ^ 2 ≤
      ((if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
        max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
          (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
           else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))) *
        powerRemainder p r x := by
  let rho : ℝ := if p ≤ 17 / 5 then 1 else 17 / 14
  let A : ℝ := (7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p
  let J : ℝ := if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
    else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2))
  have hf0 := powerRemainder_nonneg (show 1 ≤ p by linarith) x r
  have hb0 := powerRemainder_nonneg (show 1 ≤ p by linarith) r x
  have hrho : 1 ≤ rho := by dsimp [rho]; split_ifs <;> norm_num
  have hJ : powerRemainder p x r ≤ J := by
    apply le_trans (small_remainder_abs_le hp hr hq hx)
    dsimp [J]
    split_ifs with hp3
    · exact small_remainder_jensen hp hp3 hr hq
    · exact small_remainder_chord (by linarith) hr hq
  have hJ0 : 0 ≤ J := hf0.trans hJ
  have hmax0 : 0 ≤ max A J := hJ0.trans (le_max_right _ _)
  have hmax : max A J ≤ rho * max A J := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hrho) hmax0]
  change (powerRemainder p x r) ^ 2 ≤ (rho * max A J) * powerRemainder p r x
  by_cases hinner : |x| ≤ r
  · have hi := small_inner_ratio hp hpU hr hinner
    have he : (if p ≤ 17 / 5 then (7 / 4 : ℝ) else 17 / 8) *
        (p - 1) ^ 2 * r ^ (p - 2) / p = rho * A := by
      dsimp [rho, A]
      split_ifs <;> ring
    rw [he] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left A J) (by linarith)) hb0)
  · have ho := small_remainder_exterior hp hr (le_of_not_ge hinner)
    calc
      _ = powerRemainder p x r * powerRemainder p x r := by ring
      _ ≤ J * powerRemainder p x r := mul_le_mul_of_nonneg_right hJ hf0
      _ ≤ J * powerRemainder p r x := mul_le_mul_of_nonneg_left ho hJ0
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right A J).trans hmax) hb0
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
/-- The original scalar small-pair coefficient controls the complete squared energy sum. -/
private theorem sum_powerRemainder_small_pair_sq_le {ι : Type*} [Fintype ι]
    {p r q : ℝ} (hp : 2 < p) (hpU : p ≤ 17 / 4) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ q) :
    (∑ i, powerRemainder p (x i) r * (x i - r) ^ 2) ^ 2 ≤
      ((if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
        max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
          (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
           else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))) *
      (∑ i, powerRemainder p r (x i) * (x i - r) ^ 2) * ∑ i, (x i - r) ^ 2 := by
  classical
  let D : ℝ := (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
    max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
      (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
       else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))
  have hsum : (∑ i, (powerRemainder p (x i) r * (x i - r)) ^ 2) ≤
      D * ∑ i, powerRemainder p r (x i) * (x i - r) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _hi
    have h := mul_le_mul_of_nonneg_right (powerRemainder_small_pair_ratio hp hpU hr hq (hx i))
      (sq_nonneg (x i - r))
    dsimp [D]
    convert! h using 1 <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => powerRemainder p (x i) r * (x i - r)) (fun i => x i - r)
  have he : (∑ i, (powerRemainder p (x i) r * (x i - r)) * (x i - r)) =
      ∑ i, powerRemainder p (x i) r * (x i - r) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [he] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set MeasureTheory
private theorem graph_powerSum_segment_le {p B t : ℝ} (hp : 2 < p)
    (x y : Fin 2 → ℝ) (hx : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p x ≤ B) (hy : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p y ≤ B)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun i => y i + t * (x i - y i)) ≤ B := by
  have hpoint (i : Fin 2) : |y i + t * (x i - y i)| ^ p ≤
      (1 - t) * |y i| ^ p + t * |x i| ^ p := by
    have ha : |y i + t * (x i - y i)| ≤ (1 - t) * |y i| + t * |x i| := by
      calc
        _ = |(1 - t) * y i + t * x i| := by congr 1; ring
        _ ≤ |(1 - t) * y i| + |t * x i| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2),
          abs_of_nonneg ht.1]
    have hc := (convexOn_rpow (by linarith : 1 ≤ p)).2
      (show |y i| ∈ Ici (0 : ℝ) from by simpa only [Set.mem_Ici] using abs_nonneg (y i)) (show |x i| ∈ Ici (0 : ℝ) from by simpa only [Set.mem_Ici] using abs_nonneg (x i))
      (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    exact (Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)).trans (by simpa using hc)
  have hs := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin 2))) => hpoint i)
  change 1 + (∑ i, |y i + t * (x i - y i)| ^ p) ≤ B
  have hs' : (∑ i, |y i + t * (x i - y i)| ^ p) ≤
      (1 - t) * _root_.HlawkaSchatten.DiagonalConstruction.powerSum p y + t * _root_.HlawkaSchatten.DiagonalConstruction.powerSum p x := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, _root_.HlawkaSchatten.DiagonalConstruction.powerSum] using hs
  have h0 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy)
  have h1 := mul_nonneg ht.1 (sub_nonneg.mpr hx)
  nlinarith only [hs', h0, h1]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set MeasureTheory
private theorem graph_powerQuad_integral {p : ℝ} (hp : 2 < p) (x y : Fin 2 → ℝ) :
    (∫ t in (0 : ℝ)..1, (1 - t) * ((p - 1) *
      _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p (fun i => y i + t * (x i - y i)) (fun i => x i - y i))) =
      ∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2 := by
  have hc (i : Fin 2) : Continuous (fun t : ℝ =>
      (1 - t) * |y i + t * (x i - y i)| ^ (p - 2)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        fun _ => Or.inr (by linarith))
  simp only [_root_.HlawkaSchatten.DiagonalConstruction.powerQuad, Fin.sum_univ_two]
  have he (t : ℝ) : (1 - t) * ((p - 1) *
      (|y 0 + t * (x 0 - y 0)| ^ (p - 2) * (x 0 - y 0) ^ 2 +
       |y 1 + t * (x 1 - y 1)| ^ (p - 2) * (x 1 - y 1) ^ 2)) =
      (p - 1) * (((1 - t) * |y 0 + t * (x 0 - y 0)| ^ (p - 2)) * (x 0 - y 0) ^ 2) +
      (p - 1) * (((1 - t) * |y 1 + t * (x 1 - y 1)| ^ (p - 2)) * (x 1 - y 1) ^ 2) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add
    ((((hc 0).mul_const ((x 0 - y 0) ^ 2)).const_mul (p - 1)).intervalIntegrable 0 1)
    ((((hc 1).mul_const ((x 1 - y 1) ^ 2)).const_mul (p - 1)).intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  unfold powerRemainder
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Set MeasureTheory
/-- The exact graph defect lies between the scalar energy and its original prefactor. -/
private theorem lpNorm_graph_defect_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (x y : Fin 2 → ℝ) (hx : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p x ≤ b ^ (-p))
    (hy : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p y ≤ b ^ (-p)) :
    let v : Fin 3 → ℝ := ![1, y 0, y 1]
    let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
    b ^ (2 * p - 1) * (∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2) ≤
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + h) - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v - _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ∧
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + h) - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v - _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h ≤
        ∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2 := by
  dsimp only
  let v : Fin 3 → ℝ := ![1, y 0, y 1]
  let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
  let H : ℝ → ℝ := fun t => _root_.HlawkaSchatten.DiagonalConstruction.normHessian p (v + t • h) h
  let Q : ℝ → ℝ := fun t => (p - 1) *
    _root_.HlawkaSchatten.DiagonalConstruction.powerQuad p (fun i => y i + t * (x i - y i)) (fun i => x i - y i)
  have he (t : ℝ) : v + t • h =
      (![1, y 0 + t * (x 0 - y 0), y 1 + t * (x 1 - y 1)] : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [v, h]
  have hH : Continuous (fun t : ℝ => (1 - t) * H t) :=
    (continuous_const.sub continuous_id).mul (continuous_graph_normHessian hp v h rfl rfl)
  have hQ : Continuous (fun t : ℝ => (1 - t) * Q t) := by
    dsimp [Q, _root_.HlawkaSchatten.DiagonalConstruction.powerQuad]
    apply Continuous.mul (continuous_const.sub continuous_id)
    apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro i _
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).comp
      (continuous_const.add (continuous_id.mul continuous_const)).abs).mul continuous_const
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      b ^ (2 * p - 1) * Q t ≤ H t ∧ H t ≤ Q t := by
    dsimp only [H, Q]
    rw [he]
    constructor
    · exact normHessian_graph_lower hp hb
        (fun i => y i + t * (x i - y i)) (fun i => x i - y i)
        (graph_powerSum_segment_le hp x y hx hy ht)
    · exact normHessian_graph_upper hp
        (fun i => y i + t * (x i - y i)) (fun i => x i - y i)
  have hlo := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((hQ.const_mul (b ^ (2 * p - 1))).intervalIntegrable 0 1) (hH.intervalIntegrable 0 1)
    (fun t ht => by
      have hbnd := mul_le_mul_of_nonneg_left (hbound t ht).1 (sub_nonneg.mpr ht.2)
      convert! hbnd using 1 <;> ring)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (hH.intervalIntegrable 0 1) (hQ.intervalIntegrable 0 1)
    (fun t ht => mul_le_mul_of_nonneg_left (hbound t ht).2 (sub_nonneg.mpr ht.2))
  rw [intervalIntegral.integral_const_mul] at hlo
  have hI : (∫ t in (0 : ℝ)..1, (1 - t) * Q t) =
      ∑ i, powerRemainder p (x i) (y i) * (x i - y i) ^ 2 := graph_powerQuad_integral hp x y
  rw [hI] at hlo hhi
  have hT := lpNorm_graph_taylor hp v h rfl rfl
  constructor
  · exact hT.symm ▸ hlo
  · exact hT.symm ▸ hhi
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Geometry
/-- The homogeneous support defect equals the ordinary norm Bregman defect. -/
private theorem normSupportDefect_eq_bregman {p : ℝ} (hp : 2 < p)
    (x y : Fin 3 → ℝ) (hy : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y) :
    normSupportDefect p x y = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y - _root_.HlawkaSchatten.DiagonalConstruction.normSlope p y (x - y) := by
  have hself : _root_.HlawkaSchatten.DiagonalConstruction.normSlope p y y = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y := by
    have hpair : _root_.HlawkaSchatten.DiagonalConstruction.powerPair p y y = _root_.HlawkaSchatten.DiagonalConstruction.powerSum p y := by
      simpa only [_root_.HlawkaSchatten.DiagonalConstruction.powerPair, _root_.HlawkaSchatten.DiagonalConstruction.powerQuad, pow_two, mul_assoc] using powerQuad_self hp y
    unfold _root_.HlawkaSchatten.DiagonalConstruction.normSlope
    rw [powerSum_root_pred (by linarith : 0 < p), hpair,
      powerSum_eq_lpNorm_rpow (by linarith : 0 < p)]
    have he : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y ^ p = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y ^ (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y := by
      rw [← Real.rpow_add_one hy.ne']
      congr 1
      ring
    rw [he]
    simp [(Real.rpow_pos_of_pos hy (p - 1)).ne']
  rw [normSlope_eq_unitGradient hp y y hy] at hself
  rw [normSlope_eq_unitGradient hp y (x - y) hy]
  unfold normSupportDefect
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hself]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus Geometry
/-- The exact physical forward graph defect, before any quotient or positive-remainder cancellation. -/
private theorem normSupportDefect_graph {p b C : ℝ} (hp : 2 < p)
    (hb : 0 < b) (hC : 0 < C) (x y : Fin 2 → ℝ) :
    let v : Fin 3 → ℝ := ![1, y 0, y 1]
    let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
    normSupportDefect p (b • (![1, x 0, x 1] : Fin 3 → ℝ)) (C • v) =
      b * (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + h) - _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v - _root_.HlawkaSchatten.DiagonalConstruction.normSlope p v h) := by
  dsimp only
  let v : Fin 3 → ℝ := ![1, y 0, y 1]
  let h : Fin 3 → ℝ := ![0, x 0 - y 0, x 1 - y 1]
  have hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
    apply lpNorm_pos (by linarith : 0 < p)
    intro he
    have he0 := congrFun he 0
    norm_num [v] at he0
  have he : (![1, x 0, x 1] : Fin 3 → ℝ) = v + h := by
    ext i
    fin_cases i <;> simp [v, h]
  rw [normSupportDefect_pos_smul (by linarith : 0 < p) hb hC,
    normSupportDefect_eq_bregman hp _ _ hv, he]
  have heh : v + h - v = h := by abel
  rw [heh]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
/-- Original small-pair constant, including its multiplier on the entire maximum. -/
private theorem normSupportDefect_small_pair_sq_le {p b C b0 r q : ℝ}
    (hp : 2 < p) (hpU : p ≤ 17 / 4) (hb : 0 < b) (hC : 0 < C) (hb0 : 0 < b0)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (x : Fin 2 → ℝ) (hx : ∀ i, |x i| ≤ q)
    (hballx : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p x ≤ b0 ^ (-p))
    (hbally : 1 + _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun _ : Fin 2 => r) ≤ b0 ^ (-p)) :
    let D := (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
      max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
        (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
         else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))
    let X : Fin 3 → ℝ := ![1, x 0, x 1]
    let Y : Fin 3 → ℝ := ![1, r, r]
    normSupportDefect p (b • X) (C • Y) ^ 2 ≤
      (D / (C * b0 ^ (2 * p - 1))) * normSupportDefect p (C • Y) (b • X) *
        (∑ i, (b * (x i - r)) ^ 2) := by
  dsimp only
  let D := (if p ≤ 17 / 5 then (1 : ℝ) else 17 / 14) *
    max ((7 / 4 : ℝ) * (p - 1) ^ 2 * r ^ (p - 2) / p)
      (if p ≤ 3 then (p - 1) / 2 * ((2 * r + q) / 3) ^ (p - 2)
       else (p - 1) / 6 * (2 * r ^ (p - 2) + q ^ (p - 2)))
  let y : Fin 2 → ℝ := fun _ => r
  let X : Fin 3 → ℝ := ![1, x 0, x 1]
  let Y : Fin 3 → ℝ := ![1, r, r]
  let A := normSupportDefect p X Y
  let B := normSupportDefect p Y X
  let E := ∑ i, powerRemainder p (x i) r * (x i - r) ^ 2
  let R := ∑ i, powerRemainder p r (x i) * (x i - r) ^ 2
  let Z := ∑ i, (x i - r) ^ 2
  have hpref : 0 < b0 ^ (2 * p - 1) := Real.rpow_pos_of_pos hb0 _
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ =>
    mul_nonneg (powerRemainder_nonneg (by linarith) _ _) (sq_nonneg _)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ =>
    mul_nonneg (powerRemainder_nonneg (by linarith) _ _) (sq_nonneg _)
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hD : 0 ≤ D := by
    apply mul_nonneg
    · split_ifs <;> norm_num
    · apply le_trans _ (le_max_left _ _)
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (Real.rpow_nonneg hr _)) (by linarith)
  have hforward := lpNorm_graph_defect_bounds hp hb0 x y hballx hbally
  have hreverse := lpNorm_graph_defect_bounds hp hb0 y x hbally hballx
  have hf := normSupportDefect_graph hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) x y
  have hr' := normSupportDefect_graph hp (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) y x
  dsimp only at hforward hreverse
  simp only [one_smul, one_mul] at hf hr'
  rw [← hf] at hforward
  rw [← hr'] at hreverse
  have hAB : b0 ^ (2 * p - 1) * E ≤ A ∧ A ≤ E := by
    simpa only [A, E, X, Y, y] using hforward
  have hRB : b0 ^ (2 * p - 1) * R ≤ B := by
    simpa only [B, R, X, Y, y, sub_sq_comm] using hreverse.1
  have hA : 0 ≤ A := (mul_nonneg hpref.le hE).trans hAB.1
  have hAsq : A ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hA hAB.2 2
  have hscalar : E ^ 2 ≤ D * R * Z := by
    simpa only [E, D, R, Z] using sum_powerRemainder_small_pair_sq_le hp hpU hr hq x hx
  have hpaid : b0 ^ (2 * p - 1) * A ^ 2 ≤ D * B * Z := by
    calc
      _ ≤ b0 ^ (2 * p - 1) * (D * R * Z) :=
        mul_le_mul_of_nonneg_left (hAsq.trans hscalar) hpref.le
      _ = D * (b0 ^ (2 * p - 1) * R) * Z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRB hD) hZ
  rw [normSupportDefect_pos_smul (by linarith : 0 < p) hb hC,
    normSupportDefect_pos_smul (by linarith : 0 < p) hC hb]
  have hsum : (∑ i : Fin 2, (b * (x i - r)) ^ 2) = b ^ 2 * Z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  rw [hsum]
  have heR : (D / (C * b0 ^ (2 * p - 1))) *
      (C * normSupportDefect p Y X) * (b ^ 2 * Z) =
      (b ^ 2 * D * B * Z) / b0 ^ (2 * p - 1) := by
    dsimp [B]
    field_simp [hC.ne', hpref.ne']
    <;> ring
  change (b * A) ^ 2 ≤ _
  rw [heR]
  apply (le_div_iff₀ hpref).2
  have hh := mul_le_mul_of_nonneg_left hpaid (sq_nonneg b)
  convert! hh using 1 <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem small_pair_reference_domain {p Q r : ℝ} (hp : 0 < p) (hQ : 0 < Q) (hQ1 : Q < 1)
    (hr : 0 ≤ r) (hguard : (2 : ℝ)^(1/p)*r ≤ Q/largePairB p Q) :
    1+_root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun _j : Fin 2 => r) ≤ (largePairB p Q)^(-p) := by
  let b0 := largePairB p Q
  have hb0 : 0 < b0 := largePairB_pos hp hQ hQ1
  have hbp : b0^p = 1-Q^p := largePairB_rpow hp hQ hQ1
  have hk : 0 < (2 : ℝ)^(1/p) := Real.rpow_pos_of_pos (by norm_num) _
  have hkp : ((2 : ℝ)^(1/p))^p = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (1/p)*p = (1 : ℝ) by field_simp [hp.ne'], Real.rpow_one]
  have hpowers := Real.rpow_le_rpow (mul_nonneg hk.le hr) hguard hp.le
  rw [Real.mul_rpow hk.le hr, hkp, Real.div_rpow hQ.le hb0.le] at hpowers
  have hreserve : 1+Q^p/b0^p = b0^(-p) := by
    rw [Real.rpow_neg hb0.le]
    field_simp [(Real.rpow_pos_of_pos hb0 p).ne']
    nlinarith only [hbp]
  change 1+_root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun _j : Fin 2 => r) ≤ b0^(-p)
  rw [← hreserve]
  simp only [_root_.HlawkaSchatten.DiagonalConstruction.powerSum, Fin.sum_univ_two, abs_of_nonneg hr]
  linarith only [hpowers]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.solution {p Q r C n m : ℝ}
    (hp : 2 < p) (hpU : p ≤ 17/4) (hQ : 0 < Q) (hQ1 : Q < 1) (hr : 0 ≤ r)
    (hC : 0 < C) (hn : 0 < n) (hm : 0 < m)
    (v : Fin 3 → ℝ) (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0) (hTQ : pairOffNorm p v ≤ Q)
    (hguard : (2 : ℝ)^(1/p)*r ≤ Q/largePairB p Q) :
    normSupportDefect p (n • v) (m • largePairReference r C)^2 ≤
      (smallPairCoefficient p r C Q/m)*normSupportDefect p (m • largePairReference r C) (n • v)*
        ((n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2) := by
  have hp0 : 0 < p := by linarith only [hp]
  let b0 := largePairB p Q
  let x : Fin 2 → ℝ := ![v 1/v 0, v 2/v 0]
  let D := (if p ≤ 17/5 then (1 : ℝ) else 17/14)*
    max ((7/4 : ℝ)*(p-1)^2*r^(p-2)/p)
      (if p ≤ 3 then (p-1)/2*((2*r+Q/b0)/3)^(p-2)
        else (p-1)/6*(2*r^(p-2)+(Q/b0)^(p-2)))
  have hc := unit_pair_small_chart hp0 hQ hQ1 v hv hb hTQ
  have hreference := small_pair_reference_domain hp0 hQ hQ1 hr hguard
  have hs := normSupportDefect_small_pair_sq_le hp hpU (mul_pos hn hb) (mul_pos hm hC) hc.1
    hr (div_nonneg hQ.le hc.1.le) x hc.2.2.1 hc.2.2.2 hreference
  have hvec : n • v = (n*v 0) • (![1,x 0,x 1] : Fin 3 → ℝ) := by
    ext j
    fin_cases j <;> simp [x, Pi.smul_apply, smul_eq_mul] <;> field_simp [hb.ne']
  have href : m • largePairReference r C = (m*C) • (![1,r,r] : Fin 3 → ℝ) := by
    ext j
    fin_cases j <;> simp [largePairReference, Pi.smul_apply, smul_eq_mul] <;> ring
  dsimp only at hs
  rw [← hvec, ← href] at hs
  have he : (∑ j : Fin 2, ((n*v 0)*(x j-r))^2) =
      (n*(v 1-r*v 0))^2+(n*(v 2-r*v 0))^2 := by
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hb.ne']
    <;> ring
  rw [he] at hs
  have hcoef : D/((m*C)*b0^(2*p-1)) = smallPairCoefficient p r C Q/m := by
    dsimp only [smallPairCoefficient, D, b0]
    field_simp [hm.ne', hC.ne', (Real.rpow_pos_of_pos hc.1 (2*p-1)).ne']
    <;> ring
  rw [hcoef] at hs
  exact hs
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
