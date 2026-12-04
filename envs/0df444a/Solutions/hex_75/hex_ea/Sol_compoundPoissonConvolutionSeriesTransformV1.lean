-- Prove2me | solution 1 for compoundPoissonConvolutionSeriesTransformV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:29:02.55272+00:00
-- url     : https://prove2.me/submissions/1cafc4a3-29c0-42ef-bf54-f4fd18a1ea83

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (G : Measure Real) [IsProbabilityMeasure G] (lam : Real) (hLam : 0 ≤ lam) :
    ∃ M : Measure Real, IsProbabilityMeasure M ∧
      (∀ x : Real, 0 < x → (M (Ioi x)).toReal =
        Real.exp (-lam) * ∑' n : Nat, (lam^(n+1) / ((n+1).factorial : Real)) *
          ((convolutionPower G (n+1)) (Ioi x)).toReal) ∧
      (∀ t : Real, let z := ∫⁻ x : Real, ENNReal.ofReal (Real.exp (t*x)) ∂G
        z ≠ ⊤ → (∫⁻ x, ENNReal.ofReal (Real.exp (t*x)) ∂ M) =
          ENNReal.ofReal (Real.exp (lam * (z.toReal-1)))) := by
  let F := convolutionPower G
  have hProb (n : Nat) : IsProbabilityMeasure (F n) := by
    induction n with
    | zero =>
      change IsProbabilityMeasure (Measure.dirac (0 : Real))
      infer_instance
    | succ n ih =>
      letI := ih
      change IsProbabilityMeasure (Measure.map (fun z : Real × Real => z.1 + z.2) ((F n).prod G))
      exact Measure.isProbabilityMeasure_map (measurable_fst.add measurable_snd).aemeasurable
  let w (n : Nat) := Real.exp (-lam) * (lam^n / (n.factorial : Real))
  have hw (n : Nat) : 0 ≤ w n := by dsimp [w]; positivity
  let M := Measure.sum (fun n => ENNReal.ofReal (w n) • F n)
  have hS (z : Real) : HasSum (fun n : Nat => (lam*z)^n / (n.factorial : Real))
      (Real.exp (lam*z)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (lam*z)
  have hW : HasSum w 1 := by
    have h := (hS 1).mul_left (Real.exp (-lam))
    simpa only [w,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero] using h
  have hMP : IsProbabilityMeasure M := by
    constructor
    rw [show M = _ from rfl,Measure.sum_apply _ MeasurableSet.univ]
    have he (n : Nat) : (ENNReal.ofReal (w n) • F n) univ = ENNReal.ofReal (w n) := by
      letI := hProb n
      simp [Measure.smul_apply]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hW.summable,hW.tsum_eq,ENNReal.ofReal_one]
  refine ⟨M,hMP,?_,?_⟩
  · intro x hx
    let f (n : Nat) := w n * ((F n) (Ioi x)).toReal
    have hFn (n : Nat) : 0 ≤ f n := mul_nonneg (hw n) ENNReal.toReal_nonneg
    have hBound (n : Nat) : f n ≤ w n := by
      letI := hProb n
      have h : ((F n) (Ioi x)).toReal ≤ 1 := by
        simpa using (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : (F n) (Ioi x) ≤ 1))
      exact mul_le_of_le_one_right (hw n) h
    have hfs : Summable f := Summable.of_nonneg_of_le hFn hBound hW.summable
    have hEq : M (Ioi x) = ENNReal.ofReal (∑' n, f n) := by
      rw [show M = _ from rfl,Measure.sum_apply _ measurableSet_Ioi,ENNReal.ofReal_tsum_of_nonneg hFn hfs]
      apply tsum_congr
      intro n
      letI := hProb n
      rw [Measure.smul_apply,smul_eq_mul, show f n = w n * ((F n) (Ioi x)).toReal from rfl,
        ENNReal.ofReal_mul (hw n),ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hf0 : f 0 = 0 := by
      dsimp [f,F,convolutionPower]
      rw [Measure.dirac_apply' _ measurableSet_Ioi]
      have hzero : (0:Real) ∉ Ioi x := fun h => (not_lt_of_gt hx) h
      simp [indicator_of_notMem hzero]
    have hpos : 0 ≤ ∑' n, f n := tsum_nonneg hFn
    rw [hEq,ENNReal.toReal_ofReal hpos,hfs.tsum_eq_zero_add,hf0,zero_add,← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp [f,w]
    ring
  · intro t z hz
    let f (x : Real) := ENNReal.ofReal (Real.exp (t*x))
    have hfm : Measurable f := (measurable_const.mul measurable_id).exp.ennreal_ofReal
    have hmul (x y : Real) : f (x+y) = f x * f y := by
      dsimp [f]
      rw [mul_add,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hPow : ∀ n : Nat, (∫⁻ x, f x ∂ F n) = z^n := by
      intro n
      induction n with
      | zero =>
        change (∫⁻ x, f x ∂ Measure.dirac (0:Real)) = z^0
        rw [lintegral_dirac,pow_zero]
        simp [f]
      | succ n ih =>
        letI := hProb n
        let g (p : Real × Real) := p.1 + p.2
        have hg : Measurable g := measurable_fst.add measurable_snd
        change (∫⁻ x, f x ∂ Measure.map g ((F n).prod G)) = _
        rw [lintegral_map hfm hg]
        have hfg : Measurable (fun a : Real × Real => f (g a)) := hfm.comp hg
        rw [lintegral_prod _ hfg.aemeasurable]
        change (∫⁻ x, ∫⁻ y, f (x+y) ∂G ∂ F n) = _
        simp_rw [hmul,lintegral_const_mul _ hfm]
        change (∫⁻ x, f x * z ∂ F n) = _
        rw [lintegral_mul_const _ hfm,ih,pow_succ]
    change (∫⁻ x, f x ∂ M) = _
    rw [show M = _ from rfl,lintegral_sum_measure]
    simp_rw [lintegral_smul_measure,smul_eq_mul,hPow]
    let u (n : Nat) := Real.exp (-lam) * ((lam*z.toReal)^n / (n.factorial : Real))
    have hu : HasSum u (Real.exp (-lam) * Real.exp (lam*z.toReal)) := (hS z.toReal).mul_left _
    have he (n : Nat) : ENNReal.ofReal (w n) * z^n = ENNReal.ofReal (u n) := by
      rw [← ENNReal.ofReal_toReal hz,← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (hw n)]
      congr 1
      dsimp [u,w]
      rw [mul_pow]
      ring
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [u]; positivity) hu.summable,hu.tsum_eq,← Real.exp_add]
    congr 2 <;> ring
