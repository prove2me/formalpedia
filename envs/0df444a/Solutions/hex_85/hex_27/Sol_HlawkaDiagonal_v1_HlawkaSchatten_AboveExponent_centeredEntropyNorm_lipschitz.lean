-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.centeredEntropyNorm_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T01:00:55.345651+00:00
-- url     : https://prove2.me/submissions/448d54ee-bbd5-43ff-bedc-f3c004c33572

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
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
import Theorems.hex_aa.hex_92.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyGradient_dual_bound
import Theorems.hex_23.hex_b5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_abs_le
import Theorems.hex_ea.hex_a7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_centeredEntropyNorm_hasDerivAt_line
import Theorems.hex_70.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_neg
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_10.hex_01.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_smul
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
private theorem entropy_dual_pairing {p : ℝ} (hp : 1 < p) (a b : Fin 3 → ℝ) :
    |∑ i, a i * b i| ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (p / (p - 1)) a * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p b := by
  have hc : p.HolderConjugate (p / (p - 1)) := .conjExponent hp
  have hu := Real.inner_le_Lp_mul_Lq Finset.univ a b hc.symm
  have hl := Real.inner_le_Lp_mul_Lq Finset.univ (-a) b hc.symm
  have hu' : (∑ i, a i * b i) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (p / (p - 1)) a * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p b := by
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Real.norm_eq_abs] using hu
  have hl' : -(∑ i, a i * b i) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm (p / (p - 1)) a * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p b := by
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.lpNorm, Real.norm_eq_abs, Pi.neg_apply, abs_neg, neg_mul,
      Finset.sum_neg_distrib] using hl
  exact abs_le.mpr ⟨by linarith only [hl'], hu'⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
private theorem entropy_line_hasDerivAt {p : ℝ}
    (hp : p ∈ Icc (27 / 10 : ℝ) (17 / 4)) (x v : Fin 3 → ℝ) (t : ℝ)
    (ht : x + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ => centeredEntropyNorm p (x + s • v))
      (∑ i, centeredEntropyGradient p (x + t • v) i * v i) t := by
  have h0 := centeredEntropyNorm_hasDerivAt_line hp ht v
  have h0' : HasDerivAt (fun s : ℝ => centeredEntropyNorm p ((x + t • v) + s • v))
      (∑ i, centeredEntropyGradient p (x + t • v) i * v i) (t - t) := by
    simpa only [sub_self] using h0
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hh := h0'.comp (h := fun s : ℝ => s - t) t hshift
  convert! hh using 1
  · funext s
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def, id_eq]
    ring
  · simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Set
/-- The global transport includes every signed segment and all zero coordinates. -/
theorem _root_.solution {p : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (x y : Fin 3 → ℝ) :
    |centeredEntropyNorm p x - centeredEntropyNorm p y| ≤
      ((13 / 20 : ℝ) * p + 53 / 100) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x - y) := by
  have hp1 : 1 < p := by linarith only [hp.1]
  have hp0 : 0 < p := by linarith only [hp1]
  let v : Fin 3 → ℝ := y - x
  let L : ℝ := (13 / 20 : ℝ) * p + 53 / 100
  have hL : (11 / 20 : ℝ) ≤ L := by dsimp only [L]; linarith only [hp.1]
  have hNV : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x - y) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
    have he : x - y = -(y - x) := by
      ext i
      change x i - y i = -(y i - x i)
      ring
    rw [he, lpNorm_neg]
  change |centeredEntropyNorm p x - centeredEntropyNorm p y| ≤ L * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x - y)
  rw [hNV]
  by_cases hzero : ∃ t ∈ Icc (0 : ℝ) 1, x + t • v = 0
  · obtain ⟨t, ht, hzt⟩ := hzero
    have hx : x = (-t) • v := by
      ext i
      have hcoord := congrFun hzt i
      change x i + t * v i = 0 at hcoord
      change x i = -t * v i
      linarith only [hcoord]
    have hy : y = (1 - t) • v := by
      calc
        y = x + v := by
          ext i
          change y i = x i + (y i - x i)
          ring
        _ = (1 - t) • v := by
          rw [hx]
          ext i
          change -t * v i + v i = (1 - t) * v i
          ring
    have hnorm : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
      rw [hx, hy, lpNorm_smul hp0, lpNorm_smul hp0, abs_neg,
        abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      ring
    calc
      _ ≤ |centeredEntropyNorm p x| + |centeredEntropyNorm p y| := abs_sub _ _
      _ ≤ (11 / 20 : ℝ) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + (11 / 20 : ℝ) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y :=
        add_le_add (centeredEntropyNorm_abs_le hp0 x) (centeredEntropyNorm_abs_le hp0 y)
      _ = (11 / 20 : ℝ) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by rw [← mul_add, hnorm]
      _ ≤ L * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := mul_le_mul_of_nonneg_right hL (lpNorm_nonneg p v)
  · let g : ℝ → ℝ := fun t => centeredEntropyNorm p (x + t • v)
    let d : ℝ → ℝ := fun t => ∑ i, centeredEntropyGradient p (x + t • v) i * v i
    have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (d t) t := by
      apply entropy_line_hasDerivAt hp x v t
      intro he
      exact hzero ⟨t, ht, he⟩
    have hbound (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : ‖d t‖ ≤ L * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
      rw [Real.norm_eq_abs]
      exact (entropy_dual_pairing hp1 (centeredEntropyGradient p (x + t • v)) v).trans
        (mul_le_mul_of_nonneg_right (centeredEntropyGradient_dual_bound hp _) (lpNorm_nonneg p v))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
    have hpath1 : x + (1 : ℝ) • v = y := by
      ext i
      change x i + 1 * (y i - x i) = y i
      ring
    have hh : |centeredEntropyNorm p y - centeredEntropyNorm p x| ≤ L * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
      simpa only [g, zero_smul, add_zero, hpath1, sub_zero, Real.norm_eq_abs, abs_one,
        mul_one] using hmv
    simpa only [abs_sub_comm] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
