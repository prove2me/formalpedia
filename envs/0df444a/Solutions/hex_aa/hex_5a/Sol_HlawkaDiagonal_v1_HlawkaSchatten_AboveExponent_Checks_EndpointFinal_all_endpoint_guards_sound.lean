-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.all_endpoint_guards_sound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:37:27.297093+00:00
-- url     : https://prove2.me/submissions/a323bbea-1026-4c30-bb10-2497024da864

import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_80.hex_74.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairChart
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_bf.hex_ad.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_EndpointFinal_all_endpoint_guards
import Theorems.hex_0d.hex_81.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_pos
import Theorems.hex_0e.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_rpow
import Theorems.hex_7f.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_tangent
import Theorems.hex_6c.hex_15.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_fixed_power_bounds

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem exp_small_quadratic {u : ℝ} (hu : 0 ≤ u) (huU : u ≤ 10 / 27) :
    Real.exp ((347 / 500 : ℝ) * u) ≤ 1 + (347 / 500 : ℝ) * u + (53 / 200 : ℝ) * u ^ 2 := by
  let y := (347 / 500 : ℝ) * u
  have hy : 0 ≤ y := mul_nonneg (by norm_num) hu
  have hyU : y ≤ (13 / 50 : ℝ) := by dsimp only [y]; linarith only [huU]
  have he := Real.exp_bound' hy (by linarith only [hyU] : y ≤ 1) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have hc : y ^ 3 ≤ (13 / 50 : ℝ) * y ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hyU)]
  have hsq : y ^ 2 ≤ (13 / 50 : ℝ) ^ 2 := by nlinarith only [hy, hyU]
  have hq : y ^ 4 ≤ (13 / 50 : ℝ) ^ 2 * y ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hsq)]
  dsimp only [y] at he hc hq
  nlinarith only [he, hc, hq, sq_nonneg u]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The exact rational majorant prescribed by the original endpoint guard bounds kappa uniformly. -/
private theorem largePair_kappa_rational_upper {e p : ℝ} (he : (27 / 10 : ℝ) ≤ e) (hep : e ≤ p) :
    (2 : ℝ) ^ (1 / p) ≤ 1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2 := by
  have he0 : 0 < e := by linarith only [he]
  have hp0 : 0 < p := lt_of_lt_of_le he0 hep
  have hlog : Real.log 2 ≤ (347 / 500 : ℝ) := by linarith only [Real.log_two_lt_d9]
  have hratio : Real.log 2 / p ≤ (347 / 500 : ℝ) / e := by
    apply (div_le_div_iff₀ hp0 he0).2
    have hm := mul_le_mul_of_nonneg_right hlog he0.le
    have hp := mul_le_mul_of_nonneg_left hep (by norm_num : (0 : ℝ) ≤ 347 / 500)
    linarith only [hm, hp]
  have hu : 0 ≤ (1 : ℝ) / e := one_div_nonneg.mpr he0.le
  have huU : (1 : ℝ) / e ≤ 10 / 27 := (div_le_iff₀ he0).2 (by linarith only [he])
  have hm := exp_small_quadratic hu huU
  have hk : (2 : ℝ) ^ (1 / p) ≤ Real.exp ((347 / 500 : ℝ) * (1 / e)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    simpa only [mul_one_div] using hratio
  refine hk.trans ?_
  convert! hm using 1 <;> field_simp [he0.ne'] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The original two rational lower constants bound the actual Q base power. -/
private theorem largePair_endpoint_base_lower {e p : ℝ} (he : (27 / 10 : ℝ) ≤ e) (hep : e ≤ p) :
    (if e < 13 / 4 then (24 / 25 : ℝ) else 49 / 50) <
      largePairB p (3 / 10) ^ (p - 1) := by
  have hp : (27 / 10 : ℝ) ≤ p := he.trans hep
  have hp0 : 0 < p := by linarith only [hp]
  have hQ : (0 : ℝ) < 3 / 10 := by norm_num
  have hQ1 : (3 / 10 : ℝ) < 1 := by norm_num
  have hb := largePairB_pos hp0 hQ hQ1
  have hb1 : largePairB p (3 / 10) ≤ 1 :=
    (largePairB_tangent (by linarith only [hp]) hQ hQ1).trans
      (sub_le_self _ (div_nonneg (Real.rpow_nonneg hQ.le p) hp0.le))
  have hprod : largePairB p (3 / 10) ^ (p - 1) * largePairB p (3 / 10) =
      1 - (3 / 10 : ℝ) ^ p := by
    rw [← Real.rpow_add_one hb.ne', show p - 1 + 1 = p by ring]
    exact largePairB_rpow hp0 hQ hQ1
  have hbase : 1 - (3 / 10 : ℝ) ^ p ≤ largePairB p (3 / 10) ^ (p - 1) := by
    have hh := mul_le_mul_of_nonneg_left hb1 (Real.rpow_nonneg hb.le (p - 1))
    simpa only [hprod, mul_one] using hh
  by_cases hh : e < 13 / 4
  · rw [if_pos hh]
    have hpow := (Real.rpow_le_rpow_of_exponent_ge hQ hQ1.le hp).trans_lt
      largePair_fixed_power_bounds.2.1
    linarith only [hpow, hbase]
  · rw [if_neg hh]
    have hpe : (13 / 4 : ℝ) ≤ p := (le_of_not_gt hh).trans hep
    have hpow := (Real.rpow_le_rpow_of_exponent_ge hQ hQ1.le hpe).trans_lt
      largePair_fixed_power_bounds.2.2
    linarith only [hpow, hbase]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Guard (7), with its exact original rational constants, pays d(Q)>0 and L(Q)<.55 beta. -/
private theorem largePair_endpoint_guard_to_real {e p r rUpper : ℝ}
    (he : (27 / 10 : ℝ) ≤ e) (hep : e ≤ p) (hr : 0 ≤ r) (hrU : r ≤ rUpper)
    (ht : 0 < (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper)
    (htQ : (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper < 3 / 10)
    (hguard : (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper <
      (11 / 20 : ℝ) * (e - 2) * (if e < 13 / 4 then (24 / 25 : ℝ) else 49 / 50) *
        (3 / 10 - (1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2) * rUpper)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) < 11 * (p - 2) / 20 := by
  let κ := (2 : ℝ) ^ (1 / p)
  let k := 1 + (347 / 500 : ℝ) / e + (53 / 200 : ℝ) / e ^ 2
  let t := k * rUpper
  let w := if e < 13 / 4 then (24 / 25 : ℝ) else 49 / 50
  have he0 : 0 < e := by linarith only [he]
  have hp : (27 / 10 : ℝ) ≤ p := he.trans hep
  have hp0 : 0 < p := by linarith only [hp]
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hn : κ * r ≤ t :=
    (mul_le_mul_of_nonneg_right (largePair_kappa_rational_upper he hep) hr).trans
      (mul_le_mul_of_nonneg_left hrU hk)
  have hw : 0 < w := by dsimp only [w]; split <;> norm_num
  have ht0 : 0 < t := ht
  have htgap : 0 < (3 / 10 : ℝ) - t := sub_pos.mpr htQ
  have hb := largePairB_pos hp0 (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num)
  have hb1 : largePairB p (3 / 10) ≤ 1 :=
    (largePairB_tangent (by linarith only [hp]) (by norm_num) (by norm_num)).trans
      (sub_le_self _ (div_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) p) hp0.le))
  have hbase := largePair_endpoint_base_lower he hep
  have hx : κ * largePairB p (3 / 10) * r ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hb1 (mul_nonneg hκ.le hr)
    nlinarith only [hh, hn]
  have hdEq : (3 / 10 : ℝ) * largePairD p r κ (3 / 10) =
      3 / 10 - κ * largePairB p (3 / 10) * r := by
    dsimp only [largePairD, largePairV]
    ring
  have hdlow : (3 / 10 : ℝ) - t ≤ (3 / 10 : ℝ) * largePairD p r κ (3 / 10) := by
    linarith only [hx, hdEq]
  have hd : 0 < largePairD p r κ (3 / 10) := by nlinarith only [hdlow, htgap]
  have hden0 : 0 < (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) * largePairD p r κ (3 / 10) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hb _)) hd
  have hwd : 0 < w * (3 / 10 - t) := mul_pos hw htgap
  have hden : w * (3 / 10 - t) ≤
      (3 / 10 : ℝ) * largePairB p (3 / 10) ^ (p - 1) * largePairD p r κ (3 / 10) := by
    have h1 := mul_le_mul_of_nonneg_left hdlow hw.le
    have h2 := mul_le_mul_of_nonneg_right hbase.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) hd.le)
    nlinarith only [h1, h2]
  have hL : largePairL p r κ (3 / 10) ≤ t / (w * (3 / 10 - t)) := by
    unfold largePairL
    apply (div_le_div_iff₀ hden0 hwd).2
    exact (mul_le_mul_of_nonneg_right hn hwd.le).trans (mul_le_mul_of_nonneg_left hden ht0.le)
  have hfinal : t / (w * (3 / 10 - t)) < (11 / 20 : ℝ) * (e - 2) := by
    apply (div_lt_iff₀ hwd).2
    convert! hguard using 1 <;> ring
  refine ⟨hd, (hL.trans_lt hfinal).trans_le ?_⟩
  nlinarith only [hep]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal

/-- A successful original rational row pays the actual real denominator and slope inequalities. -/
private theorem endpointGuardCheck_sound (row : ℕ × ℚ × ℚ) (hc : endpointGuardCheck row = true)
    {p r : ℝ} (hep : (row.2.1 : ℝ) ≤ p) (hr : 0 ≤ r) (hrU : r ≤ (row.2.2 : ℝ)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) < 11 * (p - 2) / 20 := by
  rcases row with ⟨j,e,rUpper⟩
  let k : ℚ := 1 + (347 / 500 : ℚ) / e + (53 / 200 : ℚ) / e ^ 2
  let w : ℚ := if e < 13 / 4 then 24 / 25 else 49 / 50
  have h : (27 / 10 : ℚ) ≤ e ∧ e ≤ 17 / 4 ∧ 0 < k * rUpper ∧ k * rUpper < 3 / 10 ∧
      k * rUpper < (11 / 20 : ℚ) * (e - 2) * w * (3 / 10 - k * rUpper) := by
    exact of_decide_eq_true hc
  have hk : (k : ℝ) = 1 + (347 / 500 : ℝ) / (e : ℝ) + (53 / 200 : ℝ) / (e : ℝ) ^ 2 := by
    norm_num [k]
  have hw : (w : ℝ) = if (e : ℝ) < 13 / 4 then (24 / 25 : ℝ) else 49 / 50 := by
    by_cases he : e < 13 / 4
    · have he' : (e : ℝ) < 13 / 4 := by
        have hcast : (e : ℝ) < ((13 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr he
        norm_num at hcast ⊢
        exact hcast
      norm_num [w, he, he']
    · have he' : ¬ (e : ℝ) < 13 / 4 := by
        have hcast : ((13 / 4 : ℚ) : ℝ) ≤ (e : ℝ) := Rat.cast_le.mpr (le_of_not_gt he)
        norm_num at hcast
        exact not_lt_of_ge hcast
      norm_num [w, he, he']
  have he : (27 / 10 : ℝ) ≤ (e : ℝ) := by
    have hcast : ((27 / 10 : ℚ) : ℝ) ≤ (e : ℝ) := Rat.cast_le.mpr h.1
    norm_num at hcast ⊢
    exact hcast
  have ht : (0 : ℝ) < (k : ℝ) * (rUpper : ℝ) := by exact_mod_cast h.2.2.1
  have htQ : (k : ℝ) * (rUpper : ℝ) < (3 / 10 : ℝ) := by
    have hcast : ((k * rUpper : ℚ) : ℝ) < ((3 / 10 : ℚ) : ℝ) := Rat.cast_lt.mpr h.2.2.2.1
    push_cast at hcast
    norm_num at hcast ⊢
    exact hcast
  have hg : (k : ℝ) * (rUpper : ℝ) < (11 / 20 : ℝ) * ((e : ℝ) - 2) * (w : ℝ) *
      (3 / 10 - (k : ℝ) * (rUpper : ℝ)) := by
    have hcast : ((k * rUpper : ℚ) : ℝ) <
        (((11 / 20 : ℚ) * (e - 2) * w * (3 / 10 - k * rUpper) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr h.2.2.2.2
    push_cast at hcast
    norm_num at hcast ⊢
    exact hcast
  rw [hk] at ht htQ
  rw [hk, hw] at hg
  exact largePair_endpoint_guard_to_real he hep hr hrU ht htQ hg
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal

/-- All 309 original rows discharge their real guard on the entire closed input frame. -/
theorem _root_.solution (row : ℕ × ℚ × ℚ) (hrow : row ∈ guardRows)
    {p r : ℝ} (hep : (row.2.1 : ℝ) ≤ p) (hr : 0 ≤ r) (hrU : r ≤ (row.2.2 : ℝ)) :
    0 < largePairD p r ((2 : ℝ) ^ (1 / p)) (3 / 10) ∧
      largePairL p r ((2 : ℝ) ^ (1 / p)) (3 / 10) < 11 * (p - 2) / 20 := by
  exact endpointGuardCheck_sound row (List.all_eq_true.mp all_endpoint_guards row hrow) hep hr hrU
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
