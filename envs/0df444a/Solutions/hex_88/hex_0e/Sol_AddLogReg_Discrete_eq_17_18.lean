-- Prove2me | solution 1 for AddLogReg.Discrete.eq_17_18
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:38:00.751127+00:00
-- url     : https://prove2.me/submissions/8c4e64b2-0a53-41c6-9f7f-e8890b863708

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

set_option autoImplicit false

open MeasureTheory ProbabilityTheory AddLogReg.Discrete AddLogReg.ExpCrit

private lemma integral_bool_labels (κ : Measure Bool) [IsFiniteMeasure κ] (g : Bool → ℝ) :
    ∫ b, g b ∂κ = κ.real {true} * g true + κ.real {false} * g false := by
  rw [integral_fintype Integrable.of_finite]
  simp

theorem solution {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (hF : Measurable F)
    (hJ : AddLogReg.ExpCrit.J ν F < ⊤) :
    (∀ c : ℝ, 0 < c → ∀ x : X, ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      (AddLogReg.ExpCrit.wCondExp ν F (fun _ b => 1 - AddLogReg.ExpCrit.sgn b * c * s + c ^ 2 / 2) x ≤
          AddLogReg.ExpCrit.wCondExp ν F (fun _ b => 1 - AddLogReg.ExpCrit.sgn b * c * t + c ^ 2 / 2) x ↔
        AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b * t) x ≤ AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b * s) x)) ∧
    (∀ x : X, AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b) x =
      AddLogReg.ExpCrit.wCondExp ν F (fun _ b => if b = true then 1 else 0) x -
        AddLogReg.ExpCrit.wCondExp ν F (fun _ b => if b = false then 1 else 0) x) ∧
    (∀ x : X, ∀ s : ℝ, (s = 1 ∨ s = -1) →
      AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b * s) x ≤
        AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b * newtonClassifier ν F x) x) ∧
    (∀ f : X → ℝ, Measurable f → IsPMOne f →
      wExp ν F (fun x b => AddLogReg.ExpCrit.sgn b * f x) ≤
        wExp ν F (fun x b => AddLogReg.ExpCrit.sgn b * newtonClassifier ν F x)) := by
  classical
  let w (z : X × Bool) := Real.exp (-(sgn z.2 * F z.1))
  let d (x : X) := ∫ b, w (x, b) ∂(ν.condKernel x)
  let a (x : X) (b : Bool) := (ν.condKernel x).real {b} * w (x, b) / d x
  let m (x : X) := a x true - a x false
  have hd (x : X) : 0 < d x := by
    change 0 < ∫ b, Real.exp (-(sgn b * F x)) ∂(ν.condKernel x)
    exact integral_exp_pos Integrable.of_finite
  have hcond (g : X → Bool → ℝ) (x : X) :
      wCondExp ν F g x = a x true * g x true + a x false * g x false := by
    change (∫ b, w (x, b) * g x b ∂(ν.condKernel x)) / d x = _
    rw [integral_bool_labels (ν.condKernel x) (fun b => w (x, b) * g x b)]
    dsimp only [a]
    ring
  have hmean (x : X) : wCondExp ν F (fun _ b => sgn b) x = m x := by
    simp only [hcond, sgn, m]
    ring
  have hscore (x : X) (s : ℝ) :
      wCondExp ν F (fun _ b => sgn b * s) x = m x * s := by
    simp only [hcond, sgn, m]
    ring
  have hloss (c s : ℝ) (x : X) :
      wCondExp ν F (fun _ b => 1 - sgn b * c * s + c ^ 2 / 2) x =
        (a x true + a x false) * (1 + c ^ 2 / 2) - c * (m x * s) := by
    simp only [hcond, sgn, m]
    ring
  have hchoice (x : X) : newtonClassifier ν F x = if 0 < m x then 1 else -1 := by
    unfold newtonClassifier
    rw [hmean]
  have hbest (x : X) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      wCondExp ν F (fun _ b => sgn b * s) x ≤
        wCondExp ν F (fun _ b => sgn b * newtonClassifier ν F x) x := by
    simp only [hscore, hchoice]
    split_ifs with h <;> rcases hs with rfl | rfl <;> linarith
  refine ⟨?_, ?_, hbest, ?_⟩
  · intro c hc x s t _ _
    simp only [hloss, hscore, sub_le_sub_iff_left, mul_le_mul_iff_right₀ hc]
  · intro x
    simp [hcond, sgn]
    ring
  · intro f hfm hf
    have hsm : Measurable (fun z : X × Bool => sgn z.2) :=
      (show Measurable sgn from measurable_of_finite _).comp measurable_snd
    have hwm : Measurable w := Real.measurable_exp.comp ((hsm.mul (hF.comp measurable_fst)).neg)
    have hdm : Measurable d :=
      (hwm.stronglyMeasurable.integral_kernel_prod_right' (κ := ν.condKernel)).measurable
    have ham (b : Bool) : Measurable (fun x => a x b) :=
      (((ν.condKernel.measurable_coe (measurableSet_singleton b)).ennreal_toReal).mul
        (hwm.comp (measurable_id.prodMk measurable_const))).div hdm
    have hmm : Measurable m := (ham true).sub (ham false)
    have hnm : Measurable (newtonClassifier ν F) := by
      rw [funext hchoice]
      exact Measurable.ite (measurableSet_lt measurable_const hmm) measurable_const measurable_const
    have hn : IsPMOne (newtonClassifier ν F) := by
      intro x
      rw [hchoice]
      split_ifs <;> simp
    have hwi : Integrable w ν := by
      refine ⟨hwm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))]
      exact hJ
    let payoff (g : X → ℝ) (z : X × Bool) := w z * (sgn z.2 * g z.1)
    have hint (g : X → ℝ) (hgm : Measurable g) (hg : IsPMOne g) : Integrable (payoff g) ν := by
      refine hwi.mono (hwm.mul (hsm.mul (hgm.comp measurable_fst))).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall (fun z => ?_)
      rcases z with ⟨x, b⟩
      change ‖w (x, b) * (sgn b * g x)‖ ≤ ‖w (x, b)‖
      rcases hg x with h | h <;> cases b <;> simp [sgn, h]
    have hfi := hint f hfm hf
    have hni := hint (newtonClassifier ν F) hnm hn
    change (∫ z, payoff f z ∂ν) / (∫ z, w z ∂ν) ≤
      (∫ z, payoff (newtonClassifier ν F) z ∂ν) / (∫ z, w z ∂ν)
    apply div_le_div_of_nonneg_right _ (integral_nonneg (fun z => (Real.exp_pos _).le))
    rw [← Measure.integral_condKernel hfi, ← Measure.integral_condKernel hni]
    apply integral_mono hfi.integral_condKernel hni.integral_condKernel
    intro x
    exact (div_le_div_iff_of_pos_right (hd x)).mp (hbest x (f x) (hf x))
