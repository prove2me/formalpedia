-- Prove2me | solution 1 for simpleCountMeanFromEqualWindowVoidProbabilitiesV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:36:49.202136+00:00
-- url     : https://prove2.me/submissions/fbb12038-6620-41a8-939b-92d3395ada83

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem exponentialMeshOccupancyExpectationLimitV9 (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (fun n : Nat => ((n+1 : Nat) : ENNReal) *
      (1 - ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1)))))
      atTop (nhds (ENNReal.ofReal r)) := by
  let a (n : Nat) : ℝ := (n:ℝ)+1
  have ha : ∀ n, 0 < a n := by intro n; dsimp [a]; positivity
  have htop : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n => (a n)⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero.comp htop
  have hlim : Tendsto (fun n => a n * (1-Real.exp (-r/a n))) atTop (nhds r) := by
    by_cases hr0 : r = 0
    · simp [hr0,tendsto_const_nhds]
    let b (n : Nat) := -r/a n
    have hbn : ∀ n, b n ≠ 0 := fun n => div_ne_zero (neg_ne_zero.mpr hr0) (ha n).ne'
    have hbzero : Tendsto b atTop (nhds (0 : ℝ)) := by
      simpa only [b,div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x := -r)).mul hzero
    have hb : Tendsto b atTop (nhdsWithin (0 : ℝ) ({0}ᶜ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbzero,Eventually.of_forall hbn⟩
    have hs := (Real.hasDerivAt_exp (0:ℝ)).tendsto_slope_zero.comp hb
    have H := (tendsto_const_nhds (x := -r)).mul hs
    have hc : Tendsto (fun n => a n * (Real.exp (-r/a n)-1)) atTop (nhds (-r)) := by
      convert H using 1
      · funext n
        simp only [Function.comp_def,zero_add,Real.exp_zero,smul_eq_mul,b]
        field_simp
      · simp
    convert hc.neg using 1
    · funext n; ring
    · simp
  have hreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  convert hreal using 1
  funext n
  have hle : Real.exp (-r/a n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (ha n).le)
  simp only [Function.comp_def,ENNReal.ofReal_mul (ha n).le,
    ENNReal.ofReal_sub 1 (Real.exp_nonneg _),ENNReal.ofReal_one]
  have hx : ENNReal.ofReal (a n) = ((n+1 : Nat) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    simp [a]
  rw [hx]
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ENNReal)
    (C : (n : Nat) → Fin (n+1) → Set Ω)
    (hC : ∀ n i, MeasurableSet (C n i))
    (r : ℝ) (hr : 0 ≤ r)
    (hVoid : ∀ n i, P (C n i)ᶜ = ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1))))
    (hLe : ∀ n, ∀ᵐ w ∂P, (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) ≤ N w)
    (hEventually : ∀ᵐ w ∂P, ∀ᶠ n in atTop,
      (∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w) = N w) :
    (∫⁻ w, N w ∂P) = ENNReal.ofReal r := by
  classical
  let F (n : Nat) (w : Ω) := ∑ i : Fin (n+1), (C n i).indicator (fun _ => (1 : ENNReal)) w
  have hf (n : Nat) : Measurable (F n) :=
    Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hC n i))
  have hIntegral (n : Nat) : (∫⁻ w, F n w ∂P) = ((n+1 : Nat) : ENNReal) *
      (1 - ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1)))) := by
    unfold F
    rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hC n i))]
    have hm (i : Fin (n+1)) : P (C n i) = 1 - ENNReal.ofReal (Real.exp (-r/((n:ℝ)+1))) := by
      have h := measure_compl (μ := P) (hC n i).compl (measure_ne_top _ ((C n i)ᶜ))
      rw [compl_compl,measure_univ,hVoid n i] at h
      exact h
    simp only [lintegral_indicator_const (hC _ _),one_mul,hm,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hlim : Tendsto (fun n => ∫⁻ w, F n w ∂P) atTop (nhds (ENNReal.ofReal r)) := by
    simpa only [hIntegral] using exponentialMeshOccupancyExpectationLimitV9 r hr
  have hNlim : ∀ᵐ w ∂P, liminf (fun n => F n w) atTop = N w := by
    filter_upwards [hEventually] with w hw
    have hpoint : (fun n => F n w) =ᶠ[atTop] (fun _ => N w) := hw
    exact (tendsto_const_nhds.congr' hpoint.symm).liminf_eq
  apply le_antisymm
  · rw [← lintegral_congr_ae hNlim,← hlim.liminf_eq]
    exact lintegral_liminf_le hf
  · apply le_of_tendsto hlim
    exact Eventually.of_forall (fun n => lintegral_mono_ae (hLe n))
