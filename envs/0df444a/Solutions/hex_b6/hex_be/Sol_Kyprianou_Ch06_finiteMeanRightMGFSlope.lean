-- Prove2me | solution 1 for Kyprianou.Ch06.finiteMeanRightMGFSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:42:33.364705+00:00
-- url     : https://prove2.me/submissions/cb898b5b-6bab-4afe-ba81-f75f216c080d

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

/-- A finite-mean variable with an integrable positive exponential has right MGF slope equal to its mean. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : Omega → ℝ)
    (hX : Integrable X P) (hexp : Integrable (fun w => Real.exp (X w)) P) :
    Tendsto (fun q : ℝ => ((∫ w, Real.exp (q * X w) ∂P) - 1) / q)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ w, X w ∂P)) := by
  let F (q : ℝ) (w : Omega) := (Real.exp (q*X w)-1)/q
  have hbound (q x : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
      |(Real.exp (q*x)-1)/q| ≤ |x| + Real.exp x + 1 := by
    have hlow : x ≤ (Real.exp (q*x)-1)/q := by
      apply (le_div_iff₀ hq).mpr
      linarith [Real.add_one_le_exp (q*x)]
    have hcv := convexOn_exp.2 (mem_univ x) (mem_univ (0:ℝ))
      hq.le (sub_nonneg.mpr hq1) (by ring : q+(1-q)=1)
    simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hcv
    have hupper : (Real.exp (q*x)-1)/q ≤ Real.exp x-1 := by
      apply (div_le_iff₀ hq).mpr
      nlinarith
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le x,Real.exp_pos x]
    · linarith [abs_nonneg x]
  have hnear : ∀ᶠ q : ℝ in nhdsWithin 0 (Ioi 0), 0 < q ∧ q ≤ 1 := by
    have h : ∀ᶠ q : ℝ in nhdsWithin 0 (Ioi 0), q < 1 := nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin,h] with q hq hq1
    exact ⟨hq,hq1.le⟩
  have hlim : ∀ᵐ w ∂P, Tendsto (fun q => F q w)
      (nhdsWithin 0 (Ioi 0)) (nhds (X w)) := by
    apply Eventually.of_forall
    intro w
    have hd : HasDerivAt (fun q : ℝ => Real.exp (q*X w)) (X w) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (X w)).exp
    refine hd.tendsto_slope_zero_right.congr ?_
    intro q
    simp [F,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hm (q : ℝ) : AEMeasurable (fun w => Real.exp (q*X w)) P :=
    (aemeasurable_const.mul hX.aestronglyMeasurable.aemeasurable).exp
  have hD := tendsto_integral_filter_of_dominated_convergence
    (fun w => |X w|+Real.exp (X w)+1)
    (Eventually.of_forall (fun q => show AEStronglyMeasurable (F q) P from
      (((hm q).sub aemeasurable_const).div_const q).aestronglyMeasurable))
    (hnear.mono fun q hq => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact hbound q (X w) hq.1 hq.2)
    ((hX.abs.add hexp).add (integrable_const 1)) hlim
  refine hD.congr' ?_
  filter_upwards [hnear] with q hq
  have hi : Integrable (fun w => Real.exp (q*X w)) P := by
    apply ((hexp.add (integrable_const 1))).mono'
      (hm q).aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    change Real.exp (q*X w) ≤ Real.exp (X w)+1
    by_cases hw : 0 ≤ X w
    · have hh : q*X w ≤ X w := by nlinarith
      linarith [Real.exp_le_exp.mpr hh]
    · have hh : q*X w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.1.le (le_of_not_ge hw)
      linarith [Real.exp_le_one_iff.mpr hh,Real.exp_pos (X w)]
  simp only [F,div_eq_mul_inv,integral_mul_const,integral_sub hi (integrable_const 1),
    integral_const]
  simp [Measure.real,measure_univ]
