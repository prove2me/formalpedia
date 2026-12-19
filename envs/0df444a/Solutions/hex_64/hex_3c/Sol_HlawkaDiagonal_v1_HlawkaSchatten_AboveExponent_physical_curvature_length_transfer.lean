-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.physical_curvature_length_transfer
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:37:55.96923+00:00
-- url     : https://prove2.me/submissions/880e701d-4377-4438-b719-2ef0ea43001d

import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_43.hex_08.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_of_unit_smul

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry Set
private theorem endpoint_quadratic_minimum (c X Y : Fin 3 → ℝ)
    (hc : ∀ i, 0 < c i) (hY : Y ≠ 0) :
    ∃ a : ℝ, ∀ t : ℝ, (∑ i, c i * (X i - a * Y i) ^ 2) ≤
      ∑ i, c i * (X i - t * Y i) ^ 2 := by
  let A : ℝ := ∑ i, c i * (X i) ^ 2
  let B : ℝ := ∑ i, c i * X i * Y i
  let D : ℝ := ∑ i, c i * (Y i) ^ 2
  have hnonzero : ∃ i : Fin 3, Y i ≠ 0 := by
    by_contra! hn
    apply hY
    ext i
    exact hn i
  obtain ⟨i, hi⟩ := hnonzero
  have hD : 0 < D := by
    apply lt_of_lt_of_le (mul_pos (hc i) (sq_pos_of_ne_zero hi))
    exact Finset.single_le_sum (fun j _ => mul_nonneg (hc j).le (sq_nonneg _))
      (Finset.mem_univ i)
  have hpoly (t : ℝ) : (∑ i, c i * (X i - t * Y i) ^ 2) = A - 2 * t * B + t ^ 2 * D := by
    calc
      _ = ∑ i, (c i * (X i) ^ 2 - 2 * t * (c i * X i * Y i) +
          t ^ 2 * (c i * (Y i) ^ 2)) := by
        apply Finset.sum_congr rfl
        intro j _hj
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨B / D, fun t => ?_⟩
  rw [hpoly, hpoly]
  have hsq := mul_nonneg hD.le (sq_nonneg (t - B / D))
  have heq : A - 2 * t * B + t ^ 2 * D -
      (A - 2 * (B / D) * B + (B / D) ^ 2 * D) = D * (t - B / D) ^ 2 := by
    field_simp [hD.ne']
    <;> ring
  exact sub_nonneg.mp (heq.symm ▸ hsq)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry Set
private theorem weightedProjection_endpoint_transfer
    (c X Y : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (hY : Y ≠ 0)
    {N n L R : ℝ} (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1)
    (hleft : ∃ t : ℝ, N ^ 2 * (∑ i, c i * (X i - t * Y i) ^ 2) ≤ N * L - R)
    (hright : ∃ t : ℝ, (∑ i, c i * (X i - t * Y i) ^ 2) ≤ L - R) :
    ∃ f : ℝ, (∑ i, c i * (n * (X i - Y i) - f * Y i) ^ 2) ≤ n * L - R := by
  obtain ⟨a, ha⟩ := endpoint_quadratic_minimum c X Y hc hY
  let q : ℝ := ∑ i, c i * (X i - a * Y i) ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_nonneg (hc i).le (sq_nonneg _)
  obtain ⟨l, hl⟩ := hleft
  obtain ⟨r, hr⟩ := hright
  have hleftq : N ^ 2 * q ≤ N * L - R :=
    le_trans (mul_le_mul_of_nonneg_left (ha l) (sq_nonneg N)) hl
  have hrightq : q ≤ L - R := le_trans (ha r) hr
  have hpaid : n ^ 2 * q ≤ n * L - R := by
    by_cases hN1 : N = 1
    · have hn : n = 1 := le_antisymm hn1 (by simpa only [hN1] using hNn)
      simpa only [hn, one_pow, one_mul] using hrightq
    · have hNN : N < 1 := lt_of_le_of_ne (le_trans hNn hn1) hN1
      have h0 := mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hleftq)
      have h1 := mul_nonneg (sub_nonneg.mpr hNn) (sub_nonneg.mpr hrightq)
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hNN.le))
        (sub_nonneg.mpr hNn)) (sub_nonneg.mpr hn1)
      have hh : 0 ≤ (1 - N) * (n * L - R - n ^ 2 * q) := by
        have heq : (1 - N) * (n * L - R - n ^ 2 * q) =
            (1 - n) * (N * L - R - N ^ 2 * q) +
            (n - N) * (L - R - q) + q * (1 - N) * (n - N) * (1 - n) := by ring
        rw [heq]
        exact add_nonneg (add_nonneg h0 h1) h2
      by_contra hn
      have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hNN) (sub_neg.mpr (lt_of_not_ge hn))
      linarith only [hh, hneg]
  refine ⟨n * (a - 1), ?_⟩
  calc
    _ = ∑ i, n ^ 2 * (c i * (X i - a * Y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = n ^ 2 * q := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := hpaid
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.solution {p N n m A theta : ℝ}
    (hp : 2 < p) (hN : 0 < N) (hNn : N ≤ n) (hn1 : n ≤ 1) (hm : 0 < m)
    (c X Y : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) (hY : ∀ i, 0 < Y i)
    (hXp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1) (hYp : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1)
    (hleft : ∃ f : ℝ, (∑ i, c i*(N*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p (N • X) (m • Y)-theta*normSupportDefect p (m • Y) (N • X)))
    (hright : ∃ f : ℝ, (∑ i, c i*(1*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p ((1 : ℝ) • X) (m • Y)-theta*normSupportDefect p (m • Y) ((1 : ℝ) • X))) :
    ∃ f : ℝ, (∑ i, c i*(n*(X i-Y i)-f*Y i)^2) ≤
      A*(normSupportDefect p (n • X) (m • Y)-theta*normSupportDefect p (m • Y) (n • X)) := by
  let L := A*(1-_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X)
  let R := A*theta*m*(1-_root_.HlawkaSchatten.DiagonalConstruction.powerPair p X Y)
  have hYn : Y ≠ 0 := by
    intro he
    have hzero : Y 0 = 0 := congrFun he 0
    linarith only [hY 0, hzero]
  have hl : ∃ t : ℝ, N^2*(∑ i, c i*(X i-t*Y i)^2) ≤ N*L-R := by
    obtain ⟨f, hf⟩ := hleft
    refine ⟨1+f/N, ?_⟩
    have he : N^2*(∑ i, c i*(X i-(1+f/N)*Y i)^2) =
        ∑ i, c i*(N*(X i-Y i)-f*Y i)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      field_simp [hN.ne']
      <;> ring
    rw [he]
    convert hf using 1
    rw [normSupportDefect_of_unit_smul hp hN hm X Y hXp hYp,
      normSupportDefect_of_unit_smul hp hm hN Y X hYp hXp]
    dsimp only [L, R]
    ring
  have hr : ∃ t : ℝ, (∑ i, c i*(X i-t*Y i)^2) ≤ L-R := by
    obtain ⟨f, hf⟩ := hright
    refine ⟨1+f, ?_⟩
    have he : (∑ i, c i*(X i-(1+f)*Y i)^2) =
        ∑ i, c i*(1*(X i-Y i)-f*Y i)^2 := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [he]
    convert hf using 1
    rw [normSupportDefect_of_unit_smul hp (by norm_num : (0 : ℝ) < 1) hm X Y hXp hYp,
      normSupportDefect_of_unit_smul hp hm (by norm_num : (0 : ℝ) < 1) Y X hYp hXp]
    dsimp only [L, R]
    ring
  obtain ⟨f, hf⟩ := weightedProjection_endpoint_transfer c X Y hc hYn hN hNn hn1 hl hr
  refine ⟨f, hf.trans_eq ?_⟩
  have hn : 0 < n := hN.trans_le hNn
  rw [normSupportDefect_of_unit_smul hp hn hm X Y hXp hYp,
    normSupportDefect_of_unit_smul hp hm hn Y X hYp hXp]
  dsimp only [L, R]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
