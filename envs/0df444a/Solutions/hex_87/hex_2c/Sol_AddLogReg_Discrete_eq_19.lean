-- Prove2me | solution 1 for AddLogReg.Discrete.eq_19
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:37:41.299139+00:00
-- url     : https://prove2.me/submissions/83e1577d-1cce-4371-860a-26753cb89f56

import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_98.hex_63.Def_AddLogReg_Discrete_Setting
import Theorems.hex_a1.hex_4d.Thm_AddLogReg_Discrete_neg_y_f_eq

open MeasureTheory ProbabilityTheory

open AddLogReg.Discrete AddLogReg.ExpCrit

private noncomputable def weight {X : Type*} (F : X → ℝ) (z : X × Bool) : ℝ :=
  Real.exp (-(sgn z.2 * F z.1))

private theorem splitMass {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (a b : ℝ) :
    let D := ∫ z, weight F z ∂ν
    let g := fun z : X × Bool => weight F z * (if sgn z.2 = f z.1 then a else b)
    Integrable g ν ∧ (∫ z, g z ∂ν) = D * ((1 - err ν F f) * a + err ν F f * b) ∧
      0 < D := by
  classical
  intro D g
  have hm : Measurable (fun z : X × Bool => sgn z.2) :=
    (show Measurable sgn from measurable_of_finite _).comp measurable_snd
  have hw : Integrable (weight F) ν := by
    refine ⟨(Real.measurable_exp.comp (hm.mul (hF.comp measurable_fst)).neg).aestronglyMeasurable, ?_⟩
    unfold weight
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))]
    exact hJ
  have hd : 0 < D := integral_exp_pos hw
  let miss := {z : X × Bool | sgn z.2 ≠ f z.1}
  have hmiss : MeasurableSet miss := (measurableSet_eq_fun hm (hf.comp measurable_fst)).compl
  let v := miss.indicator (weight F)
  have hv : Integrable v ν := hw.indicator hmiss
  have he : err ν F f = (∫ z, v z ∂ν) / D := by
    unfold err wExp
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : sgn z.2 = f z.1 <;> simp [v, miss, h, weight]
  have hg : g = fun z => a * weight F z + (b - a) * v z := by
    funext z
    by_cases h : sgn z.2 = f z.1 <;> simp [g, v, miss, h] <;> ring
  rw [hg]
  refine ⟨(hw.const_mul a).add (hv.const_mul (b - a)), ?_, hd⟩
  rw [integral_add (hw.const_mul a) (hv.const_mul (b-a)), integral_const_mul, integral_const_mul, he]
  change a * D + _ = _
  field_simp [hd.ne']
  ring

private theorem weightedSplit {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (a b : ℝ) :
    wExp ν F (fun x y => if sgn y = f x then a else b) =
      (1 - err ν F f) * a + err ν F f * b := by
  obtain ⟨_, h, hd⟩ := splitMass ν F hF hJ f hf a b
  unfold wExp
  change (∫ z, weight F z * _ ∂ν) / (∫ z, weight F z ∂ν) = _
  rw [h, mul_div_cancel_left₀ _ hd.ne']

private theorem labelCases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

theorem solution {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : AddLogReg.ExpCrit.J ν F < ⊤) (f : X → ℝ) (hf : Measurable f) (hpm : IsPMOne f) :
    -wExp ν F (fun x b => AddLogReg.ExpCrit.sgn b * f x) =
      wExp ν F (fun x b => (AddLogReg.ExpCrit.sgn b - f x) ^ 2) / 2 - 1 := by
  have hp : (fun x b => sgn b * f x) = fun x b => if sgn b = f x then (1 : ℝ) else -1 := by
    funext x b
    have h := (neg_y_f_eq _ _ (labelCases b) (hpm x)).1
    by_cases he : sgn b = f x <;> simp [he] at h ⊢ <;> linarith
  have hs : (fun x b => (sgn b - f x) ^ 2) = fun x b => if sgn b = f x then (0 : ℝ) else 4 := by
    funext x b
    rcases labelCases b with hy | hy <;> rcases hpm x with hx | hx <;> norm_num [hy, hx]
  rw [hp, hs, weightedSplit ν F hF hJ f hf, weightedSplit ν F hF hJ f hf]
  ring
