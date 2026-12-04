-- Prove2me | solution 1 for Kyprianou.Ch07.finitePoissonMarginalPerturbationBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T15:44:57.758215+00:00
-- url     : https://prove2.me/submissions/a0e6afe9-fe3f-4892-b972-30e62c89a889

import Mathlib
import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

/-- A finite jump perturbation of a marginal law changes any [0,1]-valued
measurable test by at most the Poisson probability of at least one jump. -/
theorem solution (mu M : Measure ℝ) [IsProbabilityMeasure mu] [IsFiniteMeasure M]
    (t : NNReal) (f : ℝ → ℝ) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    let C := KSATSingleFlip.Connect.compoundPoisson ((t : ENNReal) • M)
    IsProbabilityMeasure (mu ∗ C) ∧
    (∀ θ : ℝ, charFun (mu ∗ C) θ = charFun mu θ *
      Complex.exp (((t : ℝ) : ℂ) *
        ∫ x, (Complex.exp (Complex.I * (((θ*x : ℝ) : ℂ))) - 1) ∂M)) ∧
    |(∫ x, f x ∂(mu ∗ C)) - ∫ x, f x ∂mu| ≤
      (t : ℝ) * (M univ).toReal := by
  classical
  dsimp only
  let rho : Measure ℝ := (t : ENNReal) • M
  letI : IsFiniteMeasure rho := by dsimp [rho]; infer_instance
  let C := KSATSingleFlip.Connect.compoundPoisson rho
  letI : IsProbabilityMeasure C := ⟨KSATSingleFlip.Connect.compound_poisson_probability rho⟩
  let N := mu ∗ C
  letI : IsProbabilityMeasure N := by dsimp [N]; infer_instance
  change IsProbabilityMeasure N ∧ _ ∧ |(∫ x, f x ∂N) - ∫ x, f x ∂mu| ≤ _
  refine ⟨inferInstance,?_,?_⟩
  · intro theta
    change charFun (mu ∗ C) theta = _
    rw [charFun_conv,Kyprianou.Ch03.momentCompoundPoissonCharFunV1 rho theta]
    dsimp [rho]
    rw [integral_smul_nnreal_measure]
    rfl
  let p := Real.exp (-(rho univ).toReal)
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hAtom : ENNReal.ofReal p • Measure.dirac (0:ℝ) ≤ C := by
    unfold C KSATSingleFlip.Connect.compoundPoisson
    rw [if_neg (measure_ne_top rho _)]
    have hh := Measure.le_sum (fun n : ℕ =>
      ENNReal.ofReal (Real.exp (-(rho univ).toReal) / (n.factorial : ℝ)) •
        KSATSingleFlip.Connect.convPow rho n) 0
    simpa [p,KSATSingleFlip.Connect.convPow] using hh
  have hDom : ENNReal.ofReal p • mu ≤ N := by
    have hm : mu ∗ (ENNReal.ofReal p • Measure.dirac (0:ℝ)) ≤ mu ∗ C := by
      change Measure.map (fun z : ℝ × ℝ => z.1 + z.2)
        (mu.prod (ENNReal.ofReal p • Measure.dirac (0:ℝ))) ≤
        Measure.map (fun z : ℝ × ℝ => z.1 + z.2) (mu.prod C)
      exact Measure.map_mono (Measure.prod_mono le_rfl hAtom) (by fun_prop)
    simpa [N,Measure.conv_smul_right,Measure.conv_dirac_zero] using hm
  have hInt (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
      (hg1 : ∀ x, g x ≤ 1) (m : Measure ℝ) [IsProbabilityMeasure m] : Integrable g m := by
    apply (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hg0 x)]; exact hg1 x)
  have hBound (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
      (hg1 : ∀ x, g x ≤ 1) :
      p * (∫ x, g x ∂mu) ≤ ∫ x, g x ∂N := by
    have h := integral_mono_measure hDom (Eventually.of_forall hg0) (hInt g hg hg0 hg1 N)
    rwa [integral_smul_measure,ENNReal.toReal_ofReal hp0,smul_eq_mul] at h
  have hL := hBound f hf h0 h1
  have hU := hBound (fun x => 1-f x) (measurable_const.sub hf)
    (fun x => sub_nonneg.mpr (h1 x)) (fun x => by linarith [h0 x])
  rw [integral_sub (integrable_const _) (hInt f hf h0 h1 mu),
      integral_sub (integrable_const _) (hInt f hf h0 h1 N)] at hU
  simp only [integral_const,probReal_univ,one_smul] at hU
  have ha : 0 ≤ ∫ x, f x ∂mu := integral_nonneg h0
  have hb : (∫ x, f x ∂mu) ≤ 1 := by
    calc
      _ ≤ ∫ x, (1:ℝ) ∂mu := integral_mono (hInt f hf h0 h1 mu) (integrable_const _) h1
      _ = 1 := by simp
  have hGap : |(∫ x, f x ∂N) - ∫ x, f x ∂mu| ≤ 1-p := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hp1) ha,
      mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hb)]
  apply hGap.trans
  have hex := Real.add_one_le_exp (-(rho univ).toReal)
  have hr : (rho univ).toReal = (t:ℝ)*(M univ).toReal := by
    simp [rho,Measure.smul_apply,ENNReal.toReal_mul]
  dsimp [p]
  linarith
