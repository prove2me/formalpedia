-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.threePoint_binaryLogVariance_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:55:47.730412+00:00
-- url     : https://prove2.me/submissions/ee6bc281-1b51-45ba-b392-f20ded7fede9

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
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private noncomputable def binaryLog (t : ℝ) : ℝ := Real.log (2 * (1 + t) / (1 - t))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private noncomputable def binaryVariance (t : ℝ) : ℝ := (1 - t ^ 2) * binaryLog t ^ 2 / 4
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem binaryLog_pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) : 0 < binaryLog t := by
  apply Real.log_pos
  apply (lt_div_iff₀ (sub_pos.mpr ht1)).mpr
  linarith only [ht]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem binaryVariance_hasDerivAt {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt binaryVariance (binaryLog t * (1 - t * binaryLog t / 2)) t := by
  have hm : 0 < 1 - t := sub_pos.mpr ht1
  have hp : 0 < 1 + t := by linarith only [ht]
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith only [hm, hp]
  have hnum : 2 * (1 + t) / (1 - t) ≠ 0 := (div_pos (by positivity) hm).ne'
  have hz0 := ((((hasDerivAt_id t).const_add 1).const_mul 2).div
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) hm.ne').log hnum
  have hz : HasDerivAt binaryLog (2 / (1 - t ^ 2)) t := by
    convert! hz0 using 1 <;> simp [binaryLog]
    all_goals field_simp [hm.ne', hp.ne', hden] <;> ring
  have hf := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).mul (hz.pow 2)).div_const 4
  convert! hf using 1 <;> simp
  all_goals field_simp [hden] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem binaryVariance_continuousAt_one_left :
    ContinuousWithinAt binaryVariance (Iio (1 : ℝ)) 1 := by
  have hU : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Tendsto (fun t : ℝ => 1 - t) (𝓝 (1 : ℝ)) (𝓝 (1 - (1 : ℝ))) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      simpa only [sub_self] using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t < 1 at ht
      exact sub_pos.mpr ht
  have hU0 := hU.mono_right nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ => (1 - t) ^ (1 / 2 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc : ContinuousAt (fun u : ℝ => u ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      hc.tendsto.comp hU0
  have hA : Tendsto (fun t : ℝ => Real.log (2 * (1 + t)))
      (𝓝[<] (1 : ℝ)) (𝓝 (Real.log 4)) := by
    have hc : ContinuousAt (fun t : ℝ => Real.log (2 * (1 + t))) 1 := by
      apply ContinuousAt.log
      · fun_prop
      · norm_num
    have hh := hc.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 (1 : ℝ))
    norm_num at hh ⊢
    exact hh
  have hL : Tendsto (fun t : ℝ => Real.log (1 - t) * (1 - t) ^ (1 / 2 : ℝ))
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)).comp hU
  have hT : Tendsto (fun t : ℝ => (1 + t) / 4) (𝓝[<] (1 : ℝ)) (𝓝 ((1 + (1 : ℝ)) / 4)) :=
    ((tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const 4)
  have hl := hT.mul (((hR.mul hA).sub hL).pow 2)
  have hlim : Tendsto (fun t : ℝ => (1 + t) / 4 *
      ((1 - t) ^ (1 / 2 : ℝ) * Real.log (2 * (1 + t)) -
        Real.log (1 - t) * (1 - t) ^ (1 / 2 : ℝ)) ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by simpa using hl
  change Tendsto binaryVariance (𝓝[<] (1 : ℝ)) (𝓝 (binaryVariance 1))
  have hf1 : binaryVariance 1 = 0 := by norm_num [binaryVariance, binaryLog]
  rw [hf1]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht ht0
  have hu : 0 < 1 - t := sub_pos.mpr ht
  have hApos : 0 < 2 * (1 + t) := by positivity
  have hrpow : ((1 - t) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 1 - t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    norm_num
  dsimp [binaryVariance, binaryLog]
  rw [Real.log_div hApos.ne' hu.ne']
  calc
    _ = (1 + t) / 4 * (((1 - t) ^ (1 / 2 : ℝ)) ^ 2 *
        (Real.log (2 * (1 + t)) - Real.log (1 - t)) ^ 2) := by ring
    _ = (1 - t ^ 2) * (Real.log (2 * (1 + t)) - Real.log (1 - t)) ^ 2 / 4 := by
      rw [hrpow]
      ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem binaryVariance_continuousOn : ContinuousOn binaryVariance (Icc (0 : ℝ) 1) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with ht1 | ht1
  · exact (binaryVariance_hasDerivAt ht.1 ht1).continuousAt.continuousWithinAt
  · subst t
    have he : Iic (1 : ℝ) = insert 1 (Iio 1) := by
      ext y
      simp only [mem_Iic, mem_insert_iff, mem_Iio, le_iff_eq_or_lt]
    have hc : ContinuousWithinAt binaryVariance (Iic (1 : ℝ)) 1 := by
      rw [he]
      exact binaryVariance_continuousAt_one_left.insert
    exact hc.mono Icc_subset_Iic_self
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
private theorem binaryLog_cutoff : binaryLog (373 / 500 : ℝ) < (53 / 20 : ℝ) := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 53 / 20) 9
  have hs : (1746 / 127 : ℝ) < ∑ i ∈ Finset.range 9, (53 / 20 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 1746 / 127) (hs.trans_le he)
  rw [Real.log_exp] at hl
  norm_num [binaryLog] at hl ⊢
  exact hl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter Set
open scoped Topology
/-- The original scalar majorant includes its continuous zero endpoint. -/
theorem _root_.solution {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t ^ 2) * (Real.log (2 * (1 + t) / (1 - t))) ^ 2 / 4 ≤ (4 / 5 : ℝ) := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) binaryVariance_continuousOn
  have hubound : binaryVariance u ≤ (4 / 5 : ℝ) := by
    by_cases hu0 : u = 0
    · subst u
      have hl : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      have hh := Real.log_two_lt_d9
      norm_num [binaryVariance, binaryLog]
      nlinarith only [hl, hh]
    by_cases hu1 : u = 1
    · subst u
      norm_num [binaryVariance, binaryLog]
    have hu0' : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hu1' : u < 1 := lt_of_le_of_ne hu.2 hu1
    have hzpos : 0 < binaryLog u := binaryLog_pos hu.1 hu1'
    have hlocal : IsLocalMax binaryVariance u := hmax.isLocalMax (Icc_mem_nhds hu0' hu1')
    have hd := hlocal.hasDerivAt_eq_zero (binaryVariance_hasDerivAt hu.1 hu1')
    have hz : u * binaryLog u = 2 := by
      rcases mul_eq_zero.mp hd with h | h
      · exact (hzpos.ne' h).elim
      · linarith only [h]
    have hucut : (373 / 500 : ℝ) < u := by
      by_contra h
      have hle : u ≤ (373 / 500 : ℝ) := le_of_not_gt h
      have hratio : 2 * (1 + u) / (1 - u) ≤
          2 * (1 + (373 / 500 : ℝ)) / (1 - (373 / 500 : ℝ)) := by
        apply (div_le_div_iff₀ (sub_pos.mpr hu1') (by norm_num)).mpr
        nlinarith only [hle]
      have hlog : binaryLog u ≤ binaryLog (373 / 500 : ℝ) :=
        Real.log_le_log (div_pos (by positivity) (sub_pos.mpr hu1')) hratio
      have hm := mul_lt_mul_of_pos_left (hlog.trans_lt binaryLog_cutoff) hu0'
      nlinarith only [hm, hle, hz]
    have hzeq : binaryLog u = 2 / u := (eq_div_iff hu0'.ne').mpr (by linarith only [hz])
    have hf : binaryVariance u = 1 / u ^ 2 - 1 := by
      dsimp only [binaryVariance]
      rw [hzeq]
      field_simp [hu0'.ne']
      ring
    have husq : (5 / 9 : ℝ) < u ^ 2 := by nlinarith only [hucut]
    have hdiv : 1 / u ^ 2 < (9 / 5 : ℝ) :=
      (div_lt_iff₀ (sq_pos_of_pos hu0')).mpr (by nlinarith only [husq])
    rw [hf]
    linarith only [hdiv]
  exact (hmax ht).trans hubound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
