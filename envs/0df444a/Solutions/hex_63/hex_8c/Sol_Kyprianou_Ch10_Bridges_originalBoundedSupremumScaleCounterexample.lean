-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:50:48.312286+00:00
-- url     : https://prove2.me/submissions/47a27fa2-ae8a-428d-ab81-a6a19f7a4e6d

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows)

private noncomputable def decline : CSBPRaw Time where
  process t ω := (ω : Mass) * ENNReal.ofReal (Real.exp (-(t : ℝ)))
  law := Measure.dirac
  probability _ := inferInstance
  measurable_coordinate t := ENNReal.continuous_coe.measurable.mul measurable_const
  starts_at x := by simp

private def mechanism : Mechanism.Parameters where
  killing := 0
  drift := -1
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem psi_eq (θ : Time) : Mechanism.psi mechanism θ = (θ : ℝ) := by
  simp [Mechanism.psi, mechanism]

private theorem identified : HasIdentifiedMechanism decline mechanism := by
  let u : ℝ → Time → ℝ := fun t θ => (θ : ℝ) * Real.exp (-t)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · simp [u]
  · intro t ht θ
    have hp : 0 ≤ u t θ := by dsimp [u]; positivity
    refine ⟨hp, ?_⟩
    rw [psi_eq, Real.coe_toNNReal _ hp]
    have h := (((hasDerivAt_id t).neg).exp.const_mul (θ : ℝ)).hasDerivWithinAt (s := Ici 0)
    simpa [u, Pi.neg_apply, mul_neg] using h
  · intro x t θ
    unfold laplace
    change (∫⁻ w, expNegMass θ (decline.process t w) ∂ Measure.dirac x) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass)
    rw [lintegral_dirac]
    have hp : 0 ≤ u (t : ℝ) θ := by dsimp [u]; positivity
    have hfin : decline.process t x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    simp only [expNegMass, hfin, ENNReal.coe_ne_top, if_false]
    simp only [decline, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal _ hp]
    congr 2
    simp [u]
    ring

private theorem constantScale : IsScaleFunction mechanism 0 (fun _ => 1) := by
  refine ⟨by simp, ?_⟩
  intro θ hθ
  rw [psi_eq, NNReal.coe_zero] at hθ
  simp only [ENNReal.ofReal_one, mul_one, psi_eq, NNReal.coe_zero, sub_zero]
  have hθ' : -(θ : ℝ) < 0 := neg_lt_zero.mpr hθ
  have hmeas : Measurable (fun z : ℝ => Real.exp (-((θ : ℝ) * z))) := by fun_prop
  have heq : (fun z : ℝ => Real.exp (-((θ : ℝ) * z))) =
      fun z => Real.exp (-(θ : ℝ) * z) := by ext z; rw [neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [heq]; exact integrableOn_exp_mul_Ioi hθ' 0)
    (Eventually.of_forall fun z => (Real.exp_pos _).le)]
  rw [heq, integral_exp_mul_Ioi hθ' 0]
  simp [div_eq_mul_inv]


private theorem singletonEdit (T : Kyprianou.Ch10.Mechanism.Parameters) (q b : ℝ≥0)
    (W : ℝ≥0 → ℝ) (hW : Kyprianou.Ch10.StageD.IsScaleFunction T q W)
    (hb : 0 < b) :
    ∃ V : ℝ≥0 → ℝ, Kyprianou.Ch10.StageD.IsScaleFunction T q V ∧
      V b = W b + 1 ∧ (∀ c, c ≠ b → V c = W c) ∧
      (∀ a, a ≠ b → 0 < W a → V b / V a ≠ W b / W a) := by
  classical
  let V : ℝ≥0 → ℝ := fun c => if c = b then W c + 1 else W c
  refine ⟨V, ⟨?_, ?_⟩, by simp [V], (fun c hc => by simp [V, hc]), ?_⟩
  · intro c
    by_cases hc : c = b
    · rw [show V c = W c + 1 by simp [V, hc]]
      exact add_nonneg (hW.1 c) zero_le_one
    · simpa [V, hc] using hW.1 c
  · intro θ hθ
    rw [← hW.2 θ hθ]
    apply lintegral_congr_ae
    have hne : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioi 0)), z ≠ (b : ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using
        (measure_singleton (b : ℝ) :
          ((volume : Measure ℝ).restrict (Set.Ioi 0)) {(b : ℝ)} = 0)
    filter_upwards [hne] with z hz
    have hzb : Real.toNNReal z ≠ b := by
      intro he
      have h0 : 0 ≤ z := by
        by_contra! hn
        rw [Real.toNNReal_of_nonpos hn.le] at he
        exact (ne_of_gt hb) he.symm
      apply hz
      rw [← he, Real.coe_toNNReal z h0]
    simp [V, hzb]
  · intro a hab ha
    simp only [V, if_pos rfl, if_neg hab, ne_eq]
    intro h
    have he := (div_left_inj' (ne_of_gt ha)).mp h
    linarith


theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 := by
  intro H
  have h := H Time (inferInstance : MeasurableSpace Time) decline mechanism
  have grow : MechanismGrows mechanism := by
    unfold MechanismGrows
    simp only [psi_eq]
    exact NNReal.tendsto_coe_atTop.mpr tendsto_id
  have original := (h identified rfl grow).1 1 2 (by norm_num) (by norm_num)
    (fun _ => 1) constantScale (by norm_num)
  obtain ⟨V,hV,_,heq,hne⟩ :=
    singletonEdit mechanism 0 1
      (fun _ => 1) constantScale (by norm_num)
  have hV2 : V 2 = 1 := heq 2 (by norm_num)
  have modified := (h identified rfl grow).1 1 2 (by norm_num) (by norm_num)
    V hV (by rw [hV2]; norm_num)
  have hsub : (2 : Time) - 1 = 1 := tsub_eq_of_eq_add (by norm_num)
  rw [hsub] at modified
  exact hne 2 (by norm_num) (by norm_num) (modified.symm.trans original)
