-- Prove2me | solution 1 for OAI.Computability.VPVNP.NormRigidity.innerProduct_of_local_costs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:17:09.466611+00:00
-- url     : https://prove2.me/submissions/6f28c7ad-a885-4aca-80d7-8e9992670109

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Star
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004
import Theorems.hex_e1.hex_d5.Thm_OAI_Computability_VPVNP_Crossing_integral_shifted_crossing

section
-- module Solutions.OAIQ684.FockCircuits_Laplace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits

private theorem weighted_exp_le_three
    (x q s t u L H : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u) :
    q * Real.exp (-t * x) ≤
      Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) +
      Real.exp (-t * L) * (if x ≤ H then q else 0) +
      Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
  have hlow : 0 ≤ Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  have hcut : 0 ≤ (if x ≤ H then q else 0) := by
    by_cases hx : x ≤ H
    · simpa [hx] using hq
    · simp [hx]
  have hmiddle : 0 ≤ Real.exp (-t * L) * (if x ≤ H then q else 0) :=
    mul_nonneg (Real.exp_nonneg _) hcut
  have hhigh : 0 ≤ Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) :=
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hq (Real.exp_nonneg _))
  by_cases hxL : x ≤ L
  · have hexp : -t * x ≤ (u - t) * L + -u * x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hxL)]
    have hbound :
        q * Real.exp (-t * x) ≤
          Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
      calc
        q * Real.exp (-t * x) ≤ q * Real.exp ((u - t) * L + -u * x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
        _ = Real.exp ((u - t) * L) * (q * Real.exp (-u * x)) := by
          rw [Real.exp_add]
          ring
    linarith
  · by_cases hxH : x ≤ H
    · have hexp : -t * x ≤ -t * L := by
        nlinarith [mul_nonneg ht (sub_nonneg.mpr (le_of_not_ge hxL))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-t * L) * (if x ≤ H then q else 0) := by
        rw [ite_eq_left hxH]
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-t * L) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-t * L) * q := mul_comm _ _
      linarith
    · have hexp : -t * x ≤ -(t - s) * H + -s * x := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hst)
          (sub_nonneg.mpr (le_of_not_ge hxH))]
      have hbound :
          q * Real.exp (-t * x) ≤
            Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
        calc
          q * Real.exp (-t * x) ≤ q * Real.exp (-(t - s) * H + -s * x) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hq
          _ = Real.exp (-(t - s) * H) * (q * Real.exp (-s * x)) := by
            rw [Real.exp_add]
            ring
      linarith

theorem laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    laplaceSeries q t -
        Real.exp ((u - t) * L) * laplaceSeries q u -
        Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s ≤
      Real.exp (-t * L) * cumulativeWeight q H := by
  let qH : ℕ → ℝ := fun e => if e ≤ H then q e else 0
  have hzero : ∀ e ∉ Finset.range (H + 1), qH e = 0 := by
    intro e he
    have hnot : ¬e ≤ H := fun hle =>
      he (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp only [qH, ite_eq_right hnot]
  have hsum_qH : Summable qH := summable_of_ne_finset_zero hzero
  have hqH_sum : (∑' e : ℕ, qH e) = cumulativeWeight q H := by
    rw [tsum_eq_sum (s := Finset.range (H + 1)) hzero]
    unfold cumulativeWeight
    apply Finset.sum_congr rfl
    intro e he
    simp only [qH, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp he))]
  have hpoint (e : ℕ) :
      q e * Real.exp (-t * (e : ℝ)) ≤
        Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
        Real.exp (-t * L) * qH e +
        Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))) := by
    simpa only [qH, Nat.cast_le] using
      weighted_exp_le_three (e : ℝ) (q e) s t u L (H : ℝ) (hq e) ht hst htu
  have hright :
      HasSum
        (fun e : ℕ =>
          Real.exp ((u - t) * L) * (q e * Real.exp (-u * (e : ℝ))) +
          Real.exp (-t * L) * qH e +
          Real.exp (-(t - s) * (H : ℝ)) * (q e * Real.exp (-s * (e : ℝ))))
        (Real.exp ((u - t) * L) * laplaceSeries q u +
          Real.exp (-t * L) * (∑' e : ℕ, qH e) +
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
    exact ((hsum_u.hasSum.mul_left _).add (hsum_qH.hasSum.mul_left _)).add
      (hsum_s.hasSum.mul_left _)
  have hbound := hasSum_le hpoint hsum_t.hasSum hright
  rw [hqH_sum] at hbound
  change laplaceSeries q t ≤
    Real.exp ((u - t) * L) * laplaceSeries q u +
      Real.exp (-t * L) * cumulativeWeight q H +
      Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s at hbound
  linarith

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_Asymptotics
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

namespace Lemmata.FockCircuits

open Filter
open scoped Topology

theorem cumulativeWeight_pos (q : ℕ → ℝ) (H : ℕ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) :
    0 < cumulativeWeight q H := by
  apply hq0.trans_le
  exact Finset.single_le_sum (fun e _ => hq e) (by simp)

theorem laplaceSeries_pos (q : ℕ → ℝ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    0 < laplaceSeries q t := by
  have h := hsum.le_tsum 0 fun e _ =>
    mul_nonneg (hq e) (Real.exp_nonneg _)
  apply hq0.trans_le
  simpa only [laplaceSeries, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    using h

theorem cumulativeWeight_le_exp_mul_laplaceSeries
    (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    cumulativeWeight q H ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
  have hpoint (e : ℕ) (he : e ∈ Finset.range (H + 1)) :
      q e ≤ Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) := by
    have heH : (e : ℝ) ≤ H := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp he)
    have heq : Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ))) =
        q e * Real.exp (t * ((H : ℝ) - e)) := by
      rw [show t * ((H : ℝ) - e) = t * (H : ℝ) + -t * (e : ℝ) by ring,
        Real.exp_add]
      ring
    rw [heq]
    have hexp : 1 ≤ Real.exp (t * ((H : ℝ) - e)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg ht (sub_nonneg.mpr heH))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (hq e)
  calc
    cumulativeWeight q H ≤ (Finset.range (H + 1)).sum
        (fun e => Real.exp (t * (H : ℝ)) * (q e * Real.exp (-t * (e : ℝ)))) :=
      Finset.sum_le_sum hpoint
    _ = Real.exp (t * (H : ℝ)) * (Finset.range (H + 1)).sum
        (fun e => q e * Real.exp (-t * (e : ℝ))) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (t * (H : ℝ)) * laplaceSeries q t := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact hsum.sum_le_tsum _ fun e _ => mul_nonneg (hq e) (Real.exp_nonneg _)

theorem log_cumulativeWeight_le (q : ℕ → ℝ) (H : ℕ) (t : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hsum : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ))) :
    Real.log (cumulativeWeight q H) ≤ t * (H : ℝ) + Real.log (laplaceSeries q t) := by
  have h := Real.log_le_log (cumulativeWeight_pos q H hq hq0)
    (cumulativeWeight_le_exp_mul_laplaceSeries q H t hq ht hsum)
  rwa [Real.log_mul (Real.exp_ne_zero _) (laplaceSeries_pos q t hq hq0 hsum).ne',
    Real.log_exp] at h

theorem exp_difference_tendsto_zero {α : Type*} {l : Filter α}
    {scale f g : α → ℝ} {A B : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B)) (hBA : B < A) :
    Tendsto (fun n => Real.exp (g n - f n)) l (𝓝 0) := by
  have hdiff := (hg.sub hf).neg_mul_atTop (sub_neg.mpr hBA) hscale
  have hd : Tendsto (fun n => g n - f n) l atBot := by
    refine hdiff.congr' ?_
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  exact Real.tendsto_exp_atBot.comp hd

theorem eventually_half_exp_le_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n) :
    ∀ᶠ n in l, Real.exp (f n) / 2 ≤ D n := by
  have hg0 := exp_difference_tendsto_zero hscale hf hg hBA
  have hh0 := exp_difference_tendsto_zero hscale hf hh hCA
  have hsmall : ∀ᶠ n in l,
      Real.exp (g n - f n) + Real.exp (h n - f n) < 1 / 2 := by
    exact (hg0.add hh0).eventually_lt_const (by norm_num)
  filter_upwards [hD, hsmall] with n hn hsmall
  have hprod (x : ℝ) : Real.exp x = Real.exp (f n) * Real.exp (x - f n) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_lt_mul_of_pos_left hsmall (Real.exp_pos (f n))
  rw [mul_add, ← hprod (g n), ← hprod (h n)] at hmul
  linarith

theorem eventually_log_lower_of_three_evaluations
    {α : Type*} {l : Filter α} {scale f g h D : α → ℝ} {A B C : ℝ}
    (hscale : Tendsto scale l atTop)
    (hf : Tendsto (fun n => f n / scale n) l (𝓝 A))
    (hg : Tendsto (fun n => g n / scale n) l (𝓝 B))
    (hh : Tendsto (fun n => h n / scale n) l (𝓝 C))
    (hBA : B < A) (hCA : C < A)
    (hD : ∀ᶠ n in l, Real.exp (f n) - Real.exp (g n) - Real.exp (h n) ≤ D n)
    {a : ℝ} (ha : a < A) :
    ∀ᶠ n in l, a < Real.log (D n) / scale n := by
  have hhalf := eventually_half_exp_le_of_three_evaluations hscale hf hg hh hBA hCA hD
  have hlogscale : Tendsto (fun n => Real.log 2 / scale n) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hscale
  have hnorm : Tendsto (fun n => (f n - Real.log 2) / scale n) l (𝓝 A) := by
    simpa only [sub_div, sub_zero] using hf.sub hlogscale
  filter_upwards [hhalf, hnorm.eventually_const_lt ha, hscale.eventually_gt_atTop 0]
    with n hn hnorm hnpos
  have hp : 0 < Real.exp (f n) / 2 := div_pos (Real.exp_pos _) (by norm_num)
  have hlog := Real.log_le_log hp hn
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlog
  exact hnorm.trans_le (div_le_div_of_nonneg_right hlog hnpos.le)

theorem scaled_laplace_log_tendsto {α : Type*} {l : Filter α}
    (q : ℕ → ℝ) {scale : α → ℝ} {I c : ℝ}
    (hscale : Tendsto scale l atTop) (hc : 0 < c)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun n => Real.log (laplaceSeries q (c / scale n)) / scale n)
      l (𝓝 (I / c)) := by
  have ht : Tendsto (fun n => c / scale n) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop hscale, ?_⟩
    filter_upwards [hscale.eventually_gt_atTop 0] with n hn
    exact div_pos hc hn
  have h := (hZ.comp ht).div_const c
  refine h.congr' ?_
  filter_upwards [hscale.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  field_simp [hc.ne', hn.ne']

theorem exp_laplaceSeries_three_evaluations
    (q : ℕ → ℝ) (H : ℕ) (s t u L : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (ht : 0 ≤ t)
    (hst : s ≤ t) (htu : t ≤ u)
    (hsum_s : Summable fun e : ℕ => q e * Real.exp (-s * (e : ℝ)))
    (hsum_t : Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hsum_u : Summable fun e : ℕ => q e * Real.exp (-u * (e : ℝ))) :
    Real.exp (t * L + Real.log (laplaceSeries q t)) -
        Real.exp (u * L + Real.log (laplaceSeries q u)) -
        Real.exp (t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s)) ≤
      cumulativeWeight q H := by
  have h := laplaceSeries_three_evaluations q H s t u L hq ht hst htu
    hsum_s hsum_t hsum_u
  have hs := laplaceSeries_pos q s hq hq0 hsum_s
  have htpos := laplaceSeries_pos q t hq hq0 hsum_t
  have hu := laplaceSeries_pos q u hq hq0 hsum_u
  calc
    _ = Real.exp (t * L) *
        (laplaceSeries q t - Real.exp ((u - t) * L) * laplaceSeries q u -
          Real.exp (-(t - s) * (H : ℝ)) * laplaceSeries q s) := by
      rw [Real.exp_add, Real.exp_log htpos,
        Real.exp_add, Real.exp_log hu,
        Real.exp_add, Real.exp_log hs]
      rw [show u * L = t * L + (u - t) * L by ring,
        show t * L - (t - s) * (H : ℝ) = t * L + -(t - s) * (H : ℝ) by ring,
        Real.exp_add, Real.exp_add]
      ring
    _ ≤ Real.exp (t * L) * (Real.exp (-t * L) * cumulativeWeight q H) :=
      mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = cumulativeWeight q H := by
      rw [← mul_assoc, ← Real.exp_add]
      simp only [show t * L + -t * L = 0 by ring, Real.exp_zero, one_mul]

private theorem normalized_energy_term (H : ℕ) (hH : 0 < H) (a : ℝ) :
    ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ) = a := by
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  calc
    _ = a * (H : ℝ) /
        (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) := by ring
    _ = a := by rw [Real.mul_self_sqrt (Nat.cast_nonneg H)]; field_simp [hHR]

private theorem energy_laplace_log_tendsto
    (q : ℕ → ℝ) (a b I : ℝ) (hb : 0 < b)
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ) +
        Real.log (laplaceSeries q (b / Real.sqrt (H : ℝ)))) / Real.sqrt (H : ℝ))
      atTop (𝓝 (a + I / b)) := by
  have hscale : Tendsto (fun H : ℕ => Real.sqrt (H : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun H : ℕ =>
      ((a / Real.sqrt (H : ℝ)) * (H : ℝ)) / Real.sqrt (H : ℝ)) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    exact (normalized_energy_term H hH a).symm
  simpa only [add_div] using hterm.add (scaled_laplace_log_tendsto q hscale hb hZ)

theorem eventually_log_cumulativeWeight_lower
    (q : ℕ → ℝ) (c r : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c) (hr : 1 < r)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2)))
    {a : ℝ} (ha : a < c / r ^ 3 + c / r) :
    ∀ᶠ H : ℕ in atTop,
      a < Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ) := by
  let f : ℕ → ℝ := fun H =>
    ((c / r ^ 3) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r * c) / Real.sqrt (H : ℝ)))
  let g : ℕ → ℝ := fun H =>
    ((c / r ^ 2) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q ((r ^ 2 * c) / Real.sqrt (H : ℝ)))
  let h : ℕ → ℝ := fun H =>
    ((c / r ^ 3 - r * c + c) / Real.sqrt (H : ℝ)) * (H : ℝ) +
      Real.log (laplaceSeries q (c / Real.sqrt (H : ℝ)))
  have hrpos : 0 < r := zero_lt_one.trans hr
  have hrc : 0 < r * c := mul_pos hrpos hc
  have hr2c : 0 < r ^ 2 * c := mul_pos (pow_pos hrpos 2) hc
  have hf : Tendsto (fun H => f H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + c / r)) := by
    have hi : c ^ 2 / (r * c) = c / r := by field_simp [hrpos.ne', hc.ne']
    simpa only [f, hi] using energy_laplace_log_tendsto q (c / r ^ 3) (r * c)
      (c ^ 2) hrc hZ
  have hg : Tendsto (fun H => g H / Real.sqrt (H : ℝ))
      atTop (𝓝 (2 * c / r ^ 2)) := by
    have hi : c / r ^ 2 + c ^ 2 / (r ^ 2 * c) = 2 * c / r ^ 2 := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 2) (r ^ 2 * c) (c ^ 2) hr2c hZ
  have hh : Tendsto (fun H => h H / Real.sqrt (H : ℝ))
      atTop (𝓝 (c / r ^ 3 + 2 * c - r * c)) := by
    have hi : c / r ^ 3 - r * c + c + c ^ 2 / c =
        c / r ^ 3 + 2 * c - r * c := by
      field_simp [hrpos.ne', hc.ne']
      ring
    rw [← hi]
    exact energy_laplace_log_tendsto q (c / r ^ 3 - r * c + c) c (c ^ 2) hc hZ
  have hgap1 : 2 * c / r ^ 2 < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - 2 * c / r ^ 2 = c * (r - 1) ^ 2 / r ^ 3 := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r ^ 3 :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) (pow_pos hrpos 3)
    linarith
  have hgap2 : c / r ^ 3 + 2 * c - r * c < c / r ^ 3 + c / r := by
    have hid : c / r ^ 3 + c / r - (c / r ^ 3 + 2 * c - r * c) =
        c * (r - 1) ^ 2 / r := by
      field_simp [hrpos.ne']
      ring
    have hpos : 0 < c * (r - 1) ^ 2 / r :=
      div_pos (mul_pos hc (pow_pos (sub_pos.mpr hr) 2)) hrpos
    linarith
  have hD : ∀ᶠ H : ℕ in atTop,
      Real.exp (f H) - Real.exp (g H) - Real.exp (h H) ≤ cumulativeWeight q H := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    let s := c / Real.sqrt (H : ℝ)
    let t := (r * c) / Real.sqrt (H : ℝ)
    let u := (r ^ 2 * c) / Real.sqrt (H : ℝ)
    let L := (H : ℝ) / r ^ 4
    have hspos : 0 < s := div_pos hc hroot
    have htpos : 0 < t := div_pos hrc hroot
    have hupos : 0 < u := div_pos hr2c hroot
    have hst : s ≤ t := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have htu : t ≤ u := div_le_div_of_nonneg_right (by nlinarith) hroot.le
    have hfEq : f H = t * L + Real.log (laplaceSeries q t) := by
      dsimp [f, t, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hgEq : g H = u * L + Real.log (laplaceSeries q u) := by
      dsimp [g, u, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
    have hhEq : h H = t * L - (t - s) * (H : ℝ) + Real.log (laplaceSeries q s) := by
      dsimp [h, t, s, L]
      congr 1
      field_simp [hrpos.ne', hroot.ne']
      ring
    rw [hfEq, hgEq, hhEq]
    exact exp_laplaceSeries_three_evaluations q H s t u L hq hq0 htpos.le hst htu
      (hsum s hspos) (hsum t htpos) (hsum u hupos)
  exact eventually_log_lower_of_three_evaluations
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hf hg hh hgap1 hgap2 hD ha

theorem log_cumulativeWeight_tendsto
    (q : ℕ → ℝ) (c : ℝ)
    (hq : ∀ e, 0 ≤ q e) (hq0 : 0 < q 0) (hc : 0 < c)
    (hsum : ∀ t : ℝ, 0 < t →
      Summable fun e : ℕ => q e * Real.exp (-t * (e : ℝ)))
    (hZ : Tendsto (fun t : ℝ => t * Real.log (laplaceSeries q t))
      (𝓝[>] 0) (𝓝 (c ^ 2))) :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight q H) / Real.sqrt (H : ℝ)) atTop (𝓝 (2 * c)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (1 : ℝ)) (𝓝 1) :=
      nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ => c / r ^ 3 + c / r)
        (𝓝[>] (1 : ℝ)) (𝓝 (2 * c)) := by
      simpa only [Pi.add_apply, Pi.div_apply, Pi.pow_apply, Function.comp_apply,
        one_pow, div_one, two_mul] using
        (tendsto_const_nhds.div (hid.pow 3) (by norm_num)).add
          (tendsto_const_nhds.div hid (by norm_num))
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, har⟩ := (hrpos.and (hlim.eventually_const_lt ha)).exists
    exact eventually_log_cumulativeWeight_lower q c r hq hq0 hc hr hsum hZ har
  · intro b hb
    have hi : c + c ^ 2 / c = 2 * c := by field_simp [hc.ne'] <;> ring
    have hlim := energy_laplace_log_tendsto q c c (c ^ 2) hc hZ
    rw [hi] at hlim
    filter_upwards [hlim.eventually_lt_const hb, eventually_gt_atTop (0 : ℕ)]
      with H hlim hH
    have hroot : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH)
    have ht : 0 < c / Real.sqrt (H : ℝ) := div_pos hc hroot
    have hle := log_cumulativeWeight_le q H (c / Real.sqrt (H : ℝ)) hq hq0 ht.le
      (hsum _ ht)
    exact (div_le_div_of_nonneg_right hle hroot.le).trans_lt hlim

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.FockCircuits_PartitionAnalysis
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.Lemmata.FockCircuits.FiniteIdentity.mark_apply _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

section

set_option autoImplicit false

open scoped BigOperators Topology

namespace Lemmata.FockCircuits

open Filter MeasureTheory Set

theorem fermionLog_pos (x : ℝ) : 0 < fermionLog x := by
  apply Real.log_pos
  linarith [Real.exp_pos (-x)]

theorem fermionLog_nonneg (x : ℝ) : 0 ≤ fermionLog x := (fermionLog_pos x).le

theorem fermionLog_le_exp (x : ℝ) : fermionLog x ≤ Real.exp (-x) := by
  have h := Real.log_le_sub_one_of_pos
    (by linarith [Real.exp_pos (-x)] : 0 < 1 + Real.exp (-x))
  dsimp [fermionLog]
  linarith

theorem fermionLog_antitone : Antitone fermionLog := by
  intro x y hxy
  apply Real.log_le_log (by linarith [Real.exp_pos (-y)])
  linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]

theorem continuous_fermionLog : Continuous fermionLog := by
  unfold fermionLog
  exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).log
    (fun x => by
      simp only [Pi.add_apply, Function.comp_apply]
      linarith [Real.exp_pos (-x)])

private theorem summable_odd_exp (t : ℝ) (ht : 0 < t) :
    Summable fun i : ℕ => Real.exp (-t * (2 * i + 1 : ℕ)) := by
  have hg := summable_geometric_of_lt_one (Real.exp_nonneg (-2 * t))
    (Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0))
  apply (hg.mul_left (Real.exp (-t))).congr
  intro i
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

private theorem finite_exp_product (t : ℝ) (I : Finset ℕ) :
    (∏ i ∈ I, Real.exp (-t * (2 * i + 1 : ℕ))) =
      Real.exp (-t * doubledEnergy I) := by
  rw [← Real.exp_sum]
  congr 1
  simp [doubledEnergy, Finset.mul_sum]

theorem summable_partition_states (t : ℝ) (ht : 0 < t) :
    Summable fun I : Finset ℕ => Real.exp (-t * doubledEnergy I) := by
  apply (summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ)))
    (summable_odd_exp t ht)).congr
  exact finite_exp_product t

private theorem partition_energy_fiber_sum (k : ℕ) (t : ℝ) :
    (∑' I : doubledEnergy ⁻¹' {k}, Real.exp (-t * doubledEnergy I.val)) =
      (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have hset : doubledEnergy ⁻¹' {k} = (partitionSlice k : Set (Finset ℕ)) := by
    ext I
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, mem_partitionSlice]
  rw [hset]
  calc
    (∑' I : (partitionSlice k : Set (Finset ℕ)), Real.exp (-t * doubledEnergy I.val)) =
        ∑ I ∈ partitionSlice k, Real.exp (-t * doubledEnergy I) :=
      Finset.tsum_subtype' (partitionSlice k)
        (fun I : Finset ℕ => Real.exp (-t * doubledEnergy I))
    _ = ∑ _I ∈ partitionSlice k, Real.exp (-t * (k : ℝ)) := by
      apply Finset.sum_congr rfl
      intro I hI
      rw [mem_partitionSlice.mp hI]
    _ = (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, partitionDimension]

theorem summable_partition_laplace (t : ℝ) (ht : 0 < t) :
    Summable fun k : ℕ => (partitionDimension k : ℝ) * Real.exp (-t * (k : ℝ)) := by
  have h := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  exact (h.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)).summable

theorem log_partition_laplace (t : ℝ) (ht : 0 < t) :
    Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) =
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
  have hprod := summable_finsetProd_of_summable_nonneg
    (fun i : ℕ => Real.exp_nonneg (-t * (2 * i + 1 : ℕ))) (summable_odd_exp t ht)
  have hgroup := (summable_partition_states t ht).hasSum.tsum_fiberwise doubledEnergy
  have hgroup' := hgroup.congr_fun (fun k => (partition_energy_fiber_sum k t).symm)
  have heuler : (∏' i : ℕ, (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) =
      ∑' I : Finset ℕ, Real.exp (-t * doubledEnergy I) := by
    rw [tprod_one_add hprod]
    exact tsum_congr (finite_exp_product t)
  have hlogs := Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hlogproduct := Real.rexp_tsum_eq_tprod
    (fun i : ℕ => by linarith [Real.exp_pos (-t * (2 * i + 1 : ℕ))]) hlogs
  have hseries : laplaceSeries (fun k => (partitionDimension k : ℝ)) t =
      Real.exp (∑' i : ℕ, Real.log (1 + Real.exp (-t * (2 * i + 1 : ℕ)))) := by
    exact hgroup'.tsum_eq.trans (heuler.symm.trans hlogproduct.symm)
  rw [hseries, Real.log_exp]
  apply tsum_congr
  intro i
  simp only [fermionLog, neg_mul]

theorem integrableOn_fermionLog : IntegrableOn fermionLog (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
    continuous_fermionLog.aestronglyMeasurable.restrict
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fermionLog_nonneg x)]
    exact fermionLog_le_exp x

theorem fermionIntegral_pos : 0 < fermionIntegral := by
  apply (integral_pos_iff_support_of_nonneg fermionLog_nonneg integrableOn_fermionLog).mpr
  have hs : Function.support fermionLog = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    change fermionLog x ≠ 0
    exact (fermionLog_pos x).ne'
  rw [hs]
  simp

theorem fermionLog_sum_bounds (t : ℝ) (ht : 0 < t) :
    fermionIntegral / (2 * t) - fermionLog 0 ≤
        ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) ∧
      (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
        fermionIntegral / (2 * t) + fermionLog 0 := by
  let f : ℝ → ℝ := fun x => fermionLog ((2 * t) * x)
  have h2t : 0 < 2 * t := by positivity
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact fermionLog_antitone (mul_le_mul_of_nonneg_left hxy h2t.le)
  have hint : IntegrableOn f (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff fermionLog 0 h2t).mpr
    simpa only [mul_zero] using integrableOn_fermionLog
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x _ => fermionLog_nonneg _
  have hsum : Summable fun i : ℕ => f (i : ℝ) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnonneg
  have hsum_shift : Summable fun i : ℕ => f ((i + 1 : ℕ) : ℝ) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum_odd : Summable fun i : ℕ => fermionLog (t * (2 * i + 1 : ℕ)) := by
    simpa only [fermionLog, neg_mul] using
      Real.summable_log_one_add_of_summable (summable_odd_exp t ht)
  have hInt : (∫ x in Ioi (0 : ℝ), f x) = fermionIntegral / (2 * t) := by
    simpa only [f, mul_zero, zero_mul, smul_eq_mul, fermionIntegral, div_eq_mul_inv, mul_comm]
      using integral_comp_mul_left_Ioi fermionLog 0 h2t
  have hupper := hanti.tsum_le_integral hint hnonneg
  have hlower := hanti.integral_le_tsum hsum hnonneg
  rw [hInt] at hupper hlower
  have hOddUpper : (∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ))) ≤
      ∑' i : ℕ, f (i : ℝ) := by
    apply hsum_odd.tsum_le_tsum _ hsum
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hOddLower : (∑' i : ℕ, f ((i + 1 : ℕ) : ℝ)) ≤
      ∑' i : ℕ, fermionLog (t * (2 * i + 1 : ℕ)) := by
    apply hsum_shift.tsum_le_tsum _ hsum_odd
    intro i
    apply fermionLog_antitone
    push_cast
    nlinarith
  have hshift := hsum.tsum_eq_zero_add
  have hf0 : f 0 = fermionLog 0 := by simp only [f, mul_zero]
  rw [hf0] at hupper
  simp only [Nat.cast_zero, hf0] at hshift
  constructor <;> linarith

theorem partition_laplace_log_error (t : ℝ) (ht : 0 < t) :
    |t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t) -
      fermionIntegral / 2| ≤ t * Real.log 2 := by
  obtain ⟨hlower, hupper⟩ := fermionLog_sum_bounds t ht
  have hlog : fermionLog 0 = Real.log 2 := by norm_num [fermionLog]
  rw [hlog] at hlower hupper
  have hlo := mul_le_mul_of_nonneg_left hlower ht.le
  have hhi := mul_le_mul_of_nonneg_left hupper ht.le
  have hInt : t * (fermionIntegral / (2 * t)) = fermionIntegral / 2 := by
    field_simp [ht.ne']
  rw [mul_sub, hInt] at hlo
  rw [mul_add, hInt] at hhi
  rw [log_partition_laplace t ht]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem partition_laplace_log_tendsto :
    Tendsto (fun t : ℝ =>
      t * Real.log (laplaceSeries (fun k => (partitionDimension k : ℝ)) t))
      (𝓝[>] 0) (𝓝 (fermionIntegral / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun t : ℝ => t * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).mul_const (Real.log 2)
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hzero
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Real.norm_eq_abs] using partition_laplace_log_error t ht

theorem partition_cumulative_log_tendsto :
    Tendsto (fun H : ℕ =>
      Real.log (cumulativeWeight (fun k => (partitionDimension k : ℝ)) H) /
        Real.sqrt (H : ℝ)) atTop (𝓝 (2 * Real.sqrt (fermionIntegral / 2))) := by
  have hI : 0 < fermionIntegral / 2 := div_pos fermionIntegral_pos (by norm_num)
  apply log_cumulativeWeight_tendsto (fun k => (partitionDimension k : ℝ))
    (Real.sqrt (fermionIntegral / 2)) (fun k => Nat.cast_nonneg _) (by simp)
    (Real.sqrt_pos.mpr hI) summable_partition_laplace
  simpa only [Real.sq_sqrt hI.le] using partition_laplace_log_tendsto

end Lemmata.FockCircuits
end
end

section
-- module Solutions.OAIQ684.VPVNP_StateCount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# State counts for the shifted crossing

Appendix B of *VP and VNP differ over every field* bounds the sizes of two
integral factorizations using different energy cutoffs. Energies here are
doubled, so a signed integer shift changes the cutoff by twice that integer.

We use the fermionic partition asymptotic from Khoruzhii's development, count
the finite-mode states, and evaluate the two dimension sequences and both
factorization bounds for the same shift.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped Topology BigOperators
open Lemmata.FockCircuits (partitionSlice partitionDimension mem_partitionSlice fermionIntegral
  fermionIntegral_pos partitionDimension_zero partition_cumulative_log_tendsto cumulativeWeight)

theorem stateExponent_pos : 0 < stateExponent :=
  div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (half_pos fermionIntegral_pos)))
    (Real.log_pos (by norm_num))

theorem cutoffCount_pos (H : ℕ) : 0 < cutoffCount H := by
  have h := Finset.single_le_sum (s := Finset.range (H+1)) (f := partitionDimension)
    (fun _ _ => Nat.zero_le _) (a := 0) (Finset.mem_range.mpr (Nat.zero_lt_succ H))
  exact (Nat.zero_lt_one.trans_le (by simpa only [partitionDimension_zero, cutoffCount] using h))

/-- The partition-function asymptotic in the logarithmic base and energy units
of the two shifted flattening bounds. -/
theorem cutoffCount_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (cutoffCount k) / Real.sqrt k)
      atTop (𝓝 stateExponent) := by
  have h := partition_cumulative_log_tendsto.div_const (Real.log 2)
  apply h.congr fun k => ?_
  simp only [cumulativeWeight, Real.logb, cutoffCount, Nat.cast_sum]
  ring

theorem tendsto_roundedQuadratic (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (roundedQuadratic a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hlower : Tendsto (fun n : ℕ ↦ a - 1 / (n : ℝ) ^ 2) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    change a - 1 / (n : ℝ) ^ 2 ≤ (⌊(n : ℝ) ^ 2 * a⌋ : ℝ) / (n : ℝ) ^ 2
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [Int.lt_floor_add_one ((n : ℝ) ^ 2 * a)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) ^ 2 := by positivity
    exact (div_le_iff₀ hn').2 (mul_comm a ((n : ℝ) ^ 2) ▸ Int.floor_le _)

private theorem tendsto_quadraticScale_toNat {g : ℕ → ℤ} {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun n : ℕ ↦ (g n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ ((g n).toNat : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) := by
  apply hg.congr'
  filter_upwards [hg.eventually_const_lt ha] with n hn
  have hnonneg : (0 : ℝ) ≤ g n := by
    by_contra! hneg
    exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _))
  have hcast := Int.toNat_of_nonneg (show 0 ≤ g n by exact_mod_cast hnonneg)
  have heq : ((g n).toNat : ℝ) = g n := by exact_mod_cast hcast
  exact congrArg (fun x : ℝ ↦ x / (n : ℝ) ^ 2) heq.symm

theorem tendsto_quadraticEnergy {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (quadraticEnergy a n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 a) :=
  tendsto_quadraticScale_toNat ha (tendsto_roundedQuadratic a)

theorem tendsto_shiftedEnergy {v w δ : ℝ} (hv : 0 < v) (hw : 0 < w) (positive : Bool)
    (h : 0 < (if positive then v + w + 2 * δ else v + w - 2 * δ)) :
    Tendsto (fun n : ℕ ↦ (shiftedEnergy v w δ positive n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (if positive then v + w + 2 * δ else v + w - 2 * δ)) := by
  have hbase := (tendsto_quadraticEnergy hv).add (tendsto_quadraticEnergy hw)
  have hdisp := (tendsto_roundedQuadratic δ).const_mul 2
  unfold shiftedEnergy
  apply tendsto_quadraticScale_toNat h
  cases positive
  · simpa only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_mul, Int.cast_ofNat, sub_div, add_div, mul_div_assoc] using hbase.sub hdisp
  · simpa only [↓reduceIte, Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      add_div, mul_div_assoc] using hbase.add hdisp

/-- The logarithmic state-count asymptotic along an integral cutoff growing as
`v * n²`. The growth constant is expressed in base two. -/
theorem count_quadratic_limit (D H : ℕ → ℕ) {c v : ℝ} (hv : 0 < v)
    (hD : Tendsto (fun k : ℕ => Real.logb 2 (D k) / Real.sqrt k) atTop (𝓝 c))
    (hH : Tendsto (fun n : ℕ => (H n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => Real.logb 2 (D (H n)) / n) atTop (𝓝 (c * Real.sqrt v)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn2 : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn
  have hHreal := hH.pos_mul_atTop hv hn2
  have hHtop : Tendsto H atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hHreal.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp [hn']
  have hs : Tendsto (fun n : ℕ => Real.sqrt (H n) / n) atTop (𝓝 (Real.sqrt v)) := by
    refine hH.sqrt.congr fun n => ?_
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ((hD.comp hHtop).mul hs).congr' ?_
  filter_upwards [hHtop.eventually_gt_atTop 0] with n hn
  have hp : Real.sqrt (H n) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  change Real.logb 2 (D (H n)) / Real.sqrt (H n) * (Real.sqrt (H n) / n) =
    Real.logb 2 (D (H n)) / n
  field_simp [hp]

/-- A fixed power of the quadratic energy cutoff has subexponential size. -/
theorem logb_polynomial_overhead (h : ℕ → ℕ) (v : ℝ) (d : ℕ)
    (hh : Tendsto (fun n : ℕ ↦ (h n : ℝ) / (n : ℝ)^2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (((h n + 1)^d : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : Tendsto (fun n : ℕ ↦ ((d : ℝ) * 3) * (Real.logb 2 n / n)) atTop (𝓝 0) := by
    simpa using hlog.const_mul ((d : ℝ) * 3)
  apply squeeze_zero' _ _ upper
  · filter_upwards with n
    apply div_nonneg _ (Nat.cast_nonneg n)
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  · filter_upwards [hh.eventually (gt_mem_nhds (show v < v + 1 by linarith)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (v+2),
      eventually_ge_atTop (1 : ℕ)] with n hn hv hn1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : 0 < (n : ℝ) := by linarith
    have hh' : (h n : ℝ) < (v + 1) * (n : ℝ)^2 :=
      (div_lt_iff₀ (sq_pos_of_pos hnpos)).mp hn
    have bound : (h n : ℝ) + 1 ≤ (n : ℝ)^3 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (n : ℝ)),
        sq_nonneg ((n : ℝ)-1)]
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_pow]
    calc
      _ ≤ (d : ℝ) * Real.logb 2 ((n : ℝ)^3) / n :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) bound) (by positivity))
          (by positivity)
      _ = _ := by rw [Real.logb_pow]; push_cast <;> ring

/-- Removing the empty state preserves any positive exponential growth rate. -/
theorem logb_pred_rate (D : ℕ → ℕ) (t : ℝ) (ht : 0 < t)
    (hD : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n) atTop (𝓝 t)) :
    Tendsto (fun n : ℕ ↦ Real.logb 2 ((D n - 1 : ℕ) : ℝ) / n) atTop (𝓝 t) := by
  have hlarge : ∀ᶠ n in atTop, 2 ≤ D n := by
    filter_upwards [hD.eventually (lt_mem_nhds ht)] with n hn
    by_contra! h
    have heq : D n = 0 ∨ D n = 1 := by omega
    rcases heq with h0 | h1 <;> simp_all
  have hlower : Tendsto (fun n : ℕ ↦ Real.logb 2 (D n : ℝ) / n - 1 / n) atTop (𝓝 t) := by
    simpa using hD.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hD
  · filter_upwards [hlarge] with n hn
    have h1 : 0 < ((D n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D n - 1 by omega)
    have h2 : (D n : ℝ) ≤ ((D n - 1 : ℕ) : ℝ) * 2 := by
      exact_mod_cast (show D n ≤ (D n - 1) * 2 by omega)
    have H := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (show 0 < D n by omega)) h2
    rw [Real.logb_mul h1.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at H
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards [hlarge] with n hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast (show 0 < D n - 1 by omega)) (by exact_mod_cast Nat.sub_le (D n) 1)

theorem crossingEnergy_count_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy t n)) / n)
      atTop (𝓝 t) := by
  have hp := div_pos ht stateExponent_pos
  have h := count_quadratic_limit cutoffCount (crossingEnergy t) (sq_pos_of_pos hp)
    cutoffCount_limit (tendsto_quadraticEnergy (sq_pos_of_pos hp))
  rwa [Real.sqrt_sq hp.le, mul_div_cancel₀ _ stateExponent_pos.ne'] at h

/-- The exponential rates in Theorem 3.1, using one integral displacement for both
bounds. The first dimension omits the empty state and the second includes it. -/
theorem shiftedCrossing_rates (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    Tendsto (fun n : ℕ => Real.logb 2 ((cutoffCount (crossingEnergy t n) - 1 : ℕ) : ℝ) / n)
      atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (cutoffCount (crossingEnergy u n)) / n)
      atTop (𝓝 u) ∧
    ∀ positive : Bool,
      Tendsto (fun n : ℕ => Real.logb 2 (crossingFactorBound t u δ positive n) / n) atTop
        (𝓝 (Real.sqrt (if positive then t^2+u^2+δ else t^2+u^2-δ))) := by
  refine ⟨logb_pred_rate _ t ht (crossingEnergy_count_limit t ht),
    crossingEnergy_count_limit u hu, ?_⟩
  intro positive
  let v := (t / stateExponent)^2
  let w := (u / stateExponent)^2
  let d := δ / (2 * stateExponent^2)
  let T := if positive then t^2+u^2+δ else t^2+u^2-δ
  have hc := stateExponent_pos
  have hv : 0 < v := sq_pos_of_pos (div_pos ht hc)
  have hw : 0 < w := sq_pos_of_pos (div_pos hu hc)
  have hT : 0 < T := by cases positive <;> dsimp [T] <;> linarith
  have hscale : (if positive then v + w + 2*d else v + w - 2*d) = T / stateExponent^2 := by
    cases positive <;> dsimp [v, w, d, T] <;> field_simp
  have hpos : 0 < (if positive then v + w + 2*d else v + w - 2*d) :=
    hscale ▸ div_pos hT (sq_pos_of_pos hc)
  have hcount := count_quadratic_limit cutoffCount (shiftedEnergy v w d positive)
    hpos cutoffCount_limit (tendsto_shiftedEnergy hv hw positive hpos)
  rw [hscale, Real.sqrt_div hT.le, Real.sqrt_sq hc.le, mul_div_cancel₀ _ hc.ne'] at hcount
  have hpoly := logb_polynomial_overhead (crossingEnergy t) v 4 (tendsto_quadraticEnergy hv)
  have htotal := hpoly.add hcount
  rw [zero_add] at htotal
  apply htotal.congr fun n => ?_
  change Real.logb 2 (((crossingEnergy t n + 1)^4 : ℕ) : ℝ) / n +
    Real.logb 2 (cutoffCount (shiftedEnergy v w d positive n)) / n =
    Real.logb 2 ((((crossingEnergy t n + 1)^4 : ℕ) *
      cutoffCount (shiftedEnergy v w d positive n) : ℕ) : ℝ) / n
  have hn : 0 < (cutoffCount (shiftedEnergy v w d positive n) : ℝ) := by
    exact_mod_cast cutoffCount_pos _
  rw [Nat.cast_mul, Real.logb_mul (by positivity) hn.ne', add_div]

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShiftedCrossing
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral factorizations for the two-wire crossing tensor

The wire labels are numbered from zero, and each of the two summands has its
own number of factor coordinates. The four integer arrays can be reduced into
any field without changing either cut.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Crossing

open Filter
open scoped BigOperators Topology

/-- Theorem 3.1 of *VP and VNP differ over every field*. For two prescribed
wire rates and one signed shift, the same integer tensors work over every field.
The limits of the two factor bounds are distinct when the shift is nonzero.
The ordinary flattening ranks follow from `IntegralCrossing.flatteningRanks`. -/
theorem shiftedCrossing (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hlo : -(t^2+u^2) < δ) (hhi : δ < t^2+u^2) :
    ∃ x y plus minus : ℕ → ℕ,
      Tendsto (fun n : ℕ => Real.logb 2 (x n) / n) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (y n) / n) atTop (𝓝 u) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (plus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2+δ))) ∧
      Tendsto (fun n : ℕ => Real.logb 2 (minus n) / n) atTop (𝓝 (Real.sqrt (t^2+u^2-δ))) ∧
      ∀ n, Nonempty (IntegralCrossing (x n) (y n) (plus n) (minus n)) := by
  obtain ⟨hx, hy, hr⟩ := shiftedCrossing_rates t u δ ht hu hlo hhi
  refine ⟨_, _, crossingFactorBound t u δ true, crossingFactorBound t u δ false,
    hx, hy, hr true, hr false, ?_⟩
  intro n
  simpa only [crossingFactorBound, Bool.false_eq_true, ↓reduceIte, add_comm
    (crossingEnergy t n : ℤ) (crossingEnergy u n : ℤ)] using
      integral_shifted_crossing (crossingEnergy t n) (crossingEnergy u n) (crossingShift δ n)

end Crossing

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NormRigidity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteEntry _root_.OAI.Computability.VPVNP.MotifParameters.Data.instFiniteOutput _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype _root_.OAI.Computability.VPVNP.Spectral.instAlgebraRatAOfCharZero
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Norm rigidity from the shifted crossing

The two flattening bounds in Theorem 3.1 give a geometric inequality on the
cost of placing the auxiliary wire endpoints. This file derives Lemma 3.2's
inner-product conclusion from that inequality. If the dual quadratic bound
fails at smooth points, both costs strictly decrease along suitable directions.
Dense differentiability of the norm supplies supporting functionals and extends
the estimate to arbitrary vectors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NormRigidity

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm's derivative at the opposite vector is the opposite functional. -/
theorem norm_deriv_neg {y : E} {g : E →L[ℝ] ℝ} (hg : HasFDerivAt (‖·‖) g y) :
    HasFDerivAt (‖·‖) (-g) (-y) := by
  simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)

private theorem normAlongMotion {x z : E} {f : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) :
    HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
  have hl : HasDerivAt (fun ε : ℝ => x - ε • z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_sub x
  simpa [Function.comp_def] using hf.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

/-- A negative derivative at zero forces a decrease for every sufficiently
small positive step, without any derivative assumptions away from zero. -/
theorem eventually_lt_of_deriv_neg {F : ℝ → ℝ} {d : ℝ}
    (hF : HasDerivAt F d 0) (hd : d < 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε < F 0 := by
  filter_upwards [hF.tendsto_slope_zero_right.eventually (eventually_lt_nhds hd),
    self_mem_nhdsWithin] with ε hε hpos
  have hpos' : 0 < ε := hpos
  simp only [zero_add, smul_eq_mul] at hε
  by_contra! hle
  exact hε.not_ge (mul_nonneg (inv_nonneg.mpr hpos'.le) (sub_nonneg.mpr hle))

/-- A common movement of two endpoints decreases their weighted lengths even
after paying the linear cost for the new segment. -/
theorem weighted_norm_motion {x y : E} {f g : E →L[ℝ] ℝ}
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u b : ℝ} {z : E} (hlt : b * ‖z‖ < (t • f + u • g) z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * b * ‖z‖ < t * ‖x‖ + u * ‖y‖ := by
  have hF := (((normAlongMotion (z := z) hf).const_mul t).add
    ((normAlongMotion (z := z) hg).const_mul u)).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const b).mul_const ‖z‖)
  have hd : t * (-f z) + u * (-g z) + 1 * b * ‖z‖ < 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul] at hlt
    linarith
  simpa using eventually_lt_of_deriv_neg hF hd

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm derivatives approximate the norm from below in every direction. -/
theorem exists_norm_derivative_approx (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : E) (f : E →L[ℝ] ℝ), HasFDerivAt (‖·‖) f z ∧
      f z = ‖z‖ ∧ ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x := by
  obtain ⟨z, hz, hxz⟩ := (dense_differentiableAt_norm (E := E)).exists_dist_lt x (half_pos hε)
  change DifferentiableAt ℝ (‖·‖) z at hz
  let f := fderiv ℝ (fun v : E => ‖v‖) z
  have hf : ‖f‖ ≤ 1 := NNReal.coe_one ▸
    norm_fderiv_le_of_lipschitz ℝ (x₀ := z) lipschitzWith_one_norm
  refine ⟨z, f, hz.hasFDerivAt, hz.fderiv_norm_self, hf, ?_⟩
  have hfxz : f z - f x ≤ ‖z - x‖ := calc
    f z - f x = f (z - x) := (map_sub f z x).symm
    _ ≤ ‖f (z - x)‖ := _root_.le_abs_self _
    _ ≤ ‖f‖ * ‖z - x‖ := f.le_opNorm _
    _ ≤ 1 * ‖z - x‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := one_mul _
  have hnxz : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
  rw [norm_sub_rev] at hfxz
  have hfz : f z = ‖z‖ := hz.fderiv_norm_self
  rw [dist_eq_norm] at hxz
  linarith

end

private theorem witness_of_lt_norm (F : E →L[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c) (hF : c < ‖F‖) :
    ∃ z : E, c * ‖z‖ < F z := by
  by_contra! hall
  apply (not_lt_of_ge (F.opNorm_le_bound hc ?_)) hF
  intro z
  rw [Real.norm_eq_abs, abs_le]
  have hn := hall (-z)
  rw [map_neg, norm_neg] at hn
  exact ⟨by linarith, hall z⟩

private theorem choose_displacement {S A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hA₂ : A^2 ≤ 2*S) (hB₂ : B^2 ≤ 2*S)
    (hbad : 2*S < A^2 + B^2) :
    ∃ δ : ℝ, -S < δ ∧ δ < S ∧ Real.sqrt (S+δ) < A ∧ Real.sqrt (S-δ) < B := by
  let δ := (A^2 - B^2) / 2
  have h₁ : -S < δ := by dsimp [δ] <;> linarith
  have h₂ : δ < S := by dsimp [δ] <;> linarith
  refine ⟨δ, h₁, h₂, ?_, ?_⟩
  · apply (Real.sqrt_lt' (by nlinarith : 0 < A)).mpr
    dsimp [δ]
    linarith
  · apply (Real.sqrt_lt' (by nlinarith : 0 < B)).mpr
    dsimp [δ]
    linarith

private theorem norm_smul_le_scalar (f : E →L[ℝ] ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : ‖f‖ ≤ 1) :
    ‖t • f‖ ≤ t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa using (mul_le_mul_of_nonneg_left hf ht)

/-- A strict failure of the dual norm inequality yields simultaneous strict descent
directions for the two crossing costs. -/
theorem crossing_descent_directions (f g : E →L[ℝ] ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hbad : 2 * (t^2 + u^2) < ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2) :
    ∃ (δ : ℝ) (zp zm : E), -(t^2+u^2) < δ ∧ δ < t^2+u^2 ∧
      Real.sqrt (t^2+u^2+δ)*‖zp‖ < (t • f + u • g) zp ∧
      Real.sqrt (t^2+u^2-δ)*‖zm‖ < (t • f - u • g) zm := by
  have hn := add_le_add (norm_smul_le_scalar f ht.le hf) (norm_smul_le_scalar g hu.le hg)
  have hquad : (t+u)^2 ≤ 2*(t^2+u^2) := by nlinarith only [sq_nonneg (t-u)]
  have hplus : ‖t • f + u • g‖ ≤ t+u := (norm_add_le _ _).trans hn
  have hminus : ‖t • f - u • g‖ ≤ t+u := (norm_sub_le _ _).trans hn
  obtain ⟨δ, hδl, hδr, hp, hm⟩ := choose_displacement (norm_nonneg _) (norm_nonneg _)
    ((pow_le_pow_left₀ (norm_nonneg _) hplus 2).trans hquad)
    ((pow_le_pow_left₀ (norm_nonneg _) hminus 2).trans hquad) hbad
  obtain ⟨zp, hzp⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hp
  obtain ⟨zm, hzm⟩ := witness_of_lt_norm _ _ (Real.sqrt_nonneg _) hm
  exact ⟨δ, zp, zm, hδl, hδr, hzp, hzm⟩

/-- A placement satisfying the crossing inequality forces the dual quadratic
estimate on any two derivatives of the norm, as in equation (3.1). -/
theorem dual_bound_of_placement (hp : CrossingPlacement E) (x y : E)
    (f g : E →L[ℝ] ℝ) (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hf' : ‖f‖ ≤ 1) (hg' : ‖g‖ ≤ 1) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    ‖t • f + u • g‖^2 + ‖t • f - u • g‖^2 ≤ 2 * (t^2 + u^2) := by
  rcases ht.eq_or_lt with h | ht
  · subst t
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar g hu hg') 2
    simpa only [zero_smul, zero_add, zero_sub, norm_neg, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  rcases hu.eq_or_lt with h | hu
  · subst u
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le_scalar f ht.le hf') 2
    simpa only [zero_smul, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), two_mul]
      using add_le_add hle hle
  by_contra! hbad
  obtain ⟨δ, zp, zm, hδl, hδr, hz, hw⟩ := crossing_descent_directions f g ht hu hf' hg' hbad
  have hw' : √(t^2 + u^2 - δ) * ‖zm‖ < (t • f + u • (-g)) zm := by
    simpa [sub_eq_add_neg] using hw
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hplus, hminus⟩ :=
    (hnear.and ((weighted_norm_motion hf hg hz).and
      (weighted_norm_motion hf (norm_deriv_neg hg) hw'))).exists
  have hpos : 0 < ε := hε
  have hplacement := hp x y (ε • zp) (ε • zm) t u δ ht hu hδl hδr
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at hplacement
  rw [norm_neg] at hminus
  rw [le_max_iff] at hplacement
  rcases hplacement with h | h <;> linarith

section

private theorem eval_le_squares (f : E →L[ℝ] ℝ) (x : E) :
    f x ≤ ‖f‖ ^ 2 / 4 + ‖x‖ ^ 2 := by
  have h := (le_abs_self (f x)).trans (f.le_opNorm x)
  nlinarith only [h, sq_nonneg (‖f‖ - 2 * ‖x‖)]

variable (D : Set (E →L[ℝ] ℝ))
    (hD : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ f ∈ D, ‖f‖ ≤ 1 ∧ ‖x‖ - ε ≤ f x)
    (hdual : ∀ f ∈ D, ∀ g ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))

include hD hdual in
/-- The two dual combinations bound the weighted evaluations at `a + b` and `a - b`.
Approximate support functionals then give the upper half of the parallelogram law. -/
theorem parallelogram_le_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let t := ‖a + b‖
  let u := ‖a - b‖
  have ht : 0 ≤ t := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  change t ^ 2 + u ^ 2 ≤ _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (2 * (t + u) + 1)
  have hpos : 0 < 2 * (t + u) + 1 := by linarith
  have hδ : 0 < δ := div_pos hε hpos
  have hscale : δ * (2 * (t + u) + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨f, hf, _, hfx⟩ := hD (a + b) δ hδ
  obtain ⟨g, hg, _, hgy⟩ := hD (a - b) δ hδ
  change t - δ ≤ f (a + b) at hfx
  change u - δ ≤ g (a - b) at hgy
  have happrox := add_le_add (mul_le_mul_of_nonneg_left hfx ht)
    (mul_le_mul_of_nonneg_left hgy hu)
  have heval := add_le_add (eval_le_squares (t • f + u • g) a)
    (eval_le_squares (t • f - u • g) b)
  simp only [map_add, map_sub] at happrox
  simp only [add_apply, sub_apply,
    smul_apply, smul_eq_mul] at heval
  linarith only [happrox, heval, hdual f hf g hg t u ht hu, hscale, hδ]

include hD hdual in
/-- Applying the upper parallelogram estimate to the sum and difference gives equality. -/
theorem parallelogram_of_dual_bound (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  apply le_antisymm (parallelogram_le_of_dual_bound D hD hdual a b)
  have h := parallelogram_le_of_dual_bound D hD hdual (a + b) (a - b)
  have ha : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
  have hb : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
  rw [ha, hb, norm_smul, norm_smul] at h
  norm_num at h
  linarith only [h]

include hD hdual in
/-- The real norm comes from an inner product whenever its approximate support
functionals satisfy the dual estimate (3.1). -/
theorem innerProduct_of_dual_bound : Nonempty (InnerProductSpace ℝ E) := by
  exact ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa only [sq] using parallelogram_of_dual_bound D hD hdual a b⟩

end

/-- The geometric implication of Lemma 3.2. In a finite-dimensional real
space the two crossing placement costs force the given norm to be Euclidean. -/
theorem innerProduct_of_placement [FiniteDimensional ℝ E] (hp : CrossingPlacement E) :
    Nonempty (InnerProductSpace ℝ E) := by
  let D : Set (E →L[ℝ] ℝ) := {f | ‖f‖ ≤ 1 ∧ ∃ x, HasFDerivAt (‖·‖) f x}
  apply innerProduct_of_dual_bound D
  · intro v ε hε
    obtain ⟨z, f, hz, _, hf, hv⟩ := exists_norm_derivative_approx v hε
    exact ⟨f, ⟨hf, z, hz⟩, hf, hv⟩
  · rintro f ⟨hf, x, hx⟩ g ⟨hg, y, hy⟩ t u ht hu
    exact dual_bound_of_placement hp x y f g hx hy hf hg ht hu

/-- The cost of adding two tensor summands contributes at most one bit beyond
the larger base-two exponent. -/
theorem exponent_le_max_add_one {A P Q : ℝ}
    (h : (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q) : A ≤ max P Q + 1 := by
  apply (Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num)).mp
  calc
    (2 : ℝ)^A ≤ (2 : ℝ)^P + (2 : ℝ)^Q := h
    _ ≤ (2 : ℝ)^(max P Q) + (2 : ℝ)^(max P Q) := add_le_add
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_left P Q))
      ((Real.rpow_le_rpow_left_iff (by norm_num)).mpr (le_max_right P Q))
    _ = (2 : ℝ)^(max P Q + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring

/-- For two exponentially scaled wire costs, subadditivity implies that the
target rate is bounded by the larger limiting cost. -/
theorem limit_le_max_of_two_powers {A P Q : ℕ → ℝ} {a p q : ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hP : Tendsto P atTop (𝓝 p)) (hQ : Tendsto Q atTop (𝓝 q))
    (h : ∀ᶠ n : ℕ in atTop, (2 : ℝ)^((n : ℝ) * A n) ≤
      (2 : ℝ)^((n : ℝ) * P n) + (2 : ℝ)^((n : ℝ) * Q n)) : a ≤ max p q := by
  have hlim : Tendsto (fun n : ℕ => max (P n) (Q n) + 1 / n) atTop (𝓝 (max p q)) := by
    simpa using (hP.max hQ).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply le_of_tendsto_of_tendsto hA hlim
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hbound := exponent_le_max_add_one hn
  rw [← mul_max_of_nonneg _ _ hn'.le] at hbound
  apply (mul_le_mul_iff_right₀ hn').mp
  rwa [mul_add, mul_one_div_cancel hn'.ne']

private theorem pow_scaled_log_rate {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : 0 < d) (c : ℝ) :
    (2 : ℝ)^((n : ℝ) * (c * (Real.logb 2 d / n))) = d^c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (n : ℝ) * (c * (Real.logb 2 d / n)) = Real.logb 2 d * c by field_simp]
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hd]

/-- The four-terminal wire inequality at a common realization scale. The
two original wires have terminal-to-terminal lengths `2*x0` and `2*y0`. In each placement
the terminal links have lengths `xp,yp` or `xm,ym` and the two centers have
distances `2*ep` and `2*em`. The two crossing ranks may have different exponential rates. -/
theorem crossingPlacement_cost_limit {X Y Rplus Rminus : ℕ → ℕ}
    {t u rp rm σ x0 y0 ep em xp yp xm ym : ℝ} (hσ : 0 < σ)
    (hX : Tendsto (fun n : ℕ => Real.logb 2 (X n) / n) atTop (𝓝 t))
    (hY : Tendsto (fun n : ℕ => Real.logb 2 (Y n) / n) atTop (𝓝 u))
    (hp : Tendsto (fun n : ℕ => Real.logb 2 (Rplus n) / n) atTop (𝓝 rp))
    (hm : Tendsto (fun n : ℕ => Real.logb 2 (Rminus n) / n) atTop (𝓝 rm))
    (hpos : ∀ᶠ n in atTop, 0 < X n ∧ 0 < Y n ∧ 0 < Rplus n ∧ 0 < Rminus n)
    (hcost : ∀ᶠ n in atTop,
      (X n : ℝ)^(2*σ*x0) * (Y n : ℝ)^(2*σ*y0) ≤
      (X n : ℝ)^(2*σ*xp) * (Y n : ℝ)^(2*σ*yp) * (Rplus n : ℝ)^(2*σ*ep) +
      (X n : ℝ)^(2*σ*xm) * (Y n : ℝ)^(2*σ*ym) * (Rminus n : ℝ)^(2*σ*em)) :
    t * x0 + u * y0 ≤ max (t * xp + u * yp + ep * rp) (t * xm + u * ym + em * rm) := by
  have bound := limit_le_max_of_two_powers
    ((hX.const_mul (2*σ*x0)).add (hY.const_mul (2*σ*y0)))
    (((hX.const_mul (2*σ*xp)).add (hY.const_mul (2*σ*yp))).add (hp.const_mul (2*σ*ep)))
    (((hX.const_mul (2*σ*xm)).add (hY.const_mul (2*σ*ym))).add (hm.const_mul (2*σ*em))) (by
      filter_upwards [hpos, hcost, eventually_gt_atTop (0 : ℕ)] with n hn hc hnpos
      obtain ⟨hx, hy, hplus, hminus⟩ := hn
      have hx' : 0 < (X n : ℝ) := by exact_mod_cast hx
      have hy' : 0 < (Y n : ℝ) := by exact_mod_cast hy
      have hp' : 0 < (Rplus n : ℝ) := by exact_mod_cast hplus
      have hm' : 0 < (Rminus n : ℝ) := by exact_mod_cast hminus
      simpa only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, mul_add,
        Real.rpow_add (show (0 : ℝ) < 2 by norm_num), pow_scaled_log_rate hnpos hx',
        pow_scaled_log_rate hnpos hy', pow_scaled_log_rate hnpos hp', pow_scaled_log_rate hnpos hm']
        using hc)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*σ by positivity)).mp
  rw [mul_max_of_nonneg _ _ (show 0 ≤ 2*σ by positivity)]
  ring_nf at bound ⊢
  exact bound

private theorem eventually_pos_of_log_rate {D : ℕ → ℕ} {d : ℝ} (hd : 0 < d)
    (hD : Tendsto (fun n : ℕ => Real.logb 2 (D n) / n) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < D n := by
  filter_upwards [hD.eventually_const_lt hd] with n hn
  by_contra! h
  rw [Nat.le_zero.mp h] at hn
  simp at hn

omit [NormedSpace ℝ E] in
/-- Theorem 3.1 turns the finite wire-cost inequality at one common realization
scale into the two geometric placement costs of Lemma 3.2. -/
theorem crossingPlacement_of_finiteCosts
    (hcost : ∀ x y zp zm : E, ∃ σ : ℝ, 0 < σ ∧ FiniteCrossingCost x y zp zm σ) :
    CrossingPlacement E := by
  intro x y zp zm t u δ ht hu hδl hδr
  obtain ⟨σ, hσ, hwire⟩ := hcost x y zp zm
  obtain ⟨X, Y, P, M, hX, hY, hP, hM, hfactors⟩ := Crossing.shiftedCrossing t u δ ht hu hδl hδr
  have hpos := (eventually_pos_of_log_rate ht hX).and ((eventually_pos_of_log_rate hu hY).and
    ((eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hP).and
     (eventually_pos_of_log_rate (Real.sqrt_pos.mpr (by linarith)) hM)))
  have h := crossingPlacement_cost_limit (x0 := ‖x‖) (y0 := ‖y‖) (ep := ‖zp‖) (em := ‖zm‖)
    (xp := ‖x-zp‖) (yp := ‖y-zp‖) (xm := ‖x-zm‖) (ym := ‖-y-zm‖) hσ hX hY hP hM hpos (by
      filter_upwards [hpos] with n ⟨hx, hy, hp, hm⟩
      exact hwire hx hy hp hm (hfactors n).some)
  simpa only [mul_comm ‖zp‖, mul_comm ‖zm‖] using h

/-- A translate of one positive rescaling of a finite configuration lies
entirely in any prescribed nonempty open set. -/
theorem exists_homothety_mem {ι : Type*} [Finite ι] (p : ι → E) {U : Set E}
    (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ ∀ i, c + r • p i ∈ U := by
  obtain ⟨c, hc⟩ := hU'
  have hi (i : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r • p i ∈ U := by
    have hcont : Continuous (fun r : ℝ => c + r • p i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun r : ℝ => c + r • p i) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
      simpa [ContinuousWithinAt] using hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
    exact hlim.eventually (hU.mem_nhds hc)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hp⟩ := (hpos.and (eventually_all.mpr hi)).exists
  exact ⟨c, r, hr, hp⟩

/-- A translated positive rescaling multiplies every pair distance by its scale. -/
theorem dist_homothety (c x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist (c + r • x) (c + r • y) = r * dist x y := by
  simp [dist_smul₀, Real.norm_of_nonneg hr]

private theorem dist_to_neg (x : E) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

/-- From scaled spectral costs on every finite configuration in an open set,
obtain the two placement inequalities on the whole normed space. -/
theorem placement_of_local_costs {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    CrossingPlacement E := by
  apply crossingPlacement_of_finiteCosts
  intro x y zp zm
  let p : Fin 8 → E := ![x, -x, y, -y, zp, -zp, zm, -zm]
  obtain ⟨c, r, hr, hc⟩ := exists_homothety_mem p hU hne
  obtain ⟨σ, hσ, hp⟩ := hcost (fun i => c + r • p i) hc
  refine ⟨σ*r, mul_pos hσ hr, ?_⟩
  intro X Y P M hx hy hP hM factor
  have hh := hp hx hy hP hM factor
  simp only [dist_homothety c _ _ hr.le] at hh
  change (X : ℝ)^(σ*(r*dist x (-x))) * (Y : ℝ)^(σ*(r*dist y (-y))) ≤
    (X : ℝ)^(σ*(r*dist x zp)+σ*(r*dist (-x) (-zp))) *
      (Y : ℝ)^(σ*(r*dist y zp)+σ*(r*dist (-y) (-zp))) * (P : ℝ)^(σ*(r*dist zp (-zp))) +
    (X : ℝ)^(σ*(r*dist x zm)+σ*(r*dist (-x) (-zm))) *
      (Y : ℝ)^(σ*(r*dist (-y) zm)+σ*(r*dist y (-zm))) * (M : ℝ)^(σ*(r*dist zm (-zm))) at hh
  have hflip : dist y (-zm) = dist (-y) zm := by simpa using (dist_neg_neg y (-zm)).symm
  simp only [dist_to_neg, dist_neg_neg, hflip] at hh
  simp only [dist_eq_norm] at hh
  convert hh using 1 <;> first | (with_reducible_and_instances rfl) | (ring_nf)

/-- A finite-dimensional norm is Euclidean if some nonempty open set satisfies
the two finite crossing costs at a common scale for every eight-point configuration. -/
theorem innerProduct_of_local_costs_oai [FiniteDimensional ℝ E] {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty)
    (hcost : ∀ p : Fin 8 → E, (∀ i, p i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ EightPointCrossingCost (fun i j => σ * dist (p i) (p j))) :
    Nonempty (InnerProductSpace ℝ E) :=
  innerProduct_of_placement (placement_of_local_costs hU hne hcost)

end NormRigidity

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.NormRigidity.innerProduct_of_local_costs_oai.{u_1} := @OAI.Computability.VPVNP.NormRigidity.innerProduct_of_local_costs_oai.{u_1}
