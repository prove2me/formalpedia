-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_right_box_upper_approximants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:48:54.524621+00:00
-- url     : https://prove2.me/submissions/13527eb7-8662-4144-9b29-1a6e55393bae

import Theorems.hex_d8.hex_bd.Thm_LoeffenRenaud2010_Bridges_affine_minorant_and_cash_contact
import Theorems.hex_57.hex_6b.Thm_LoeffenRenaud2010_Bridges_actual_affine_candidate_regularity
import Theorems.hex_47.hex_7e.Thm_LoeffenRenaud2010_Bridges_right_box_average_derivatives
import Theorems.hex_a2.hex_00.Thm_LoeffenRenaud2010_Bridges_right_box_average_cash_minorant
import Theorems.hex_48.hex_e4.Thm_LoeffenRenaud2010_Bridges_right_box_approximation
import Theorems.hex_6d.hex_fe.Thm_LoeffenRenaud2010_Bridges_actual_uniform_generator_envelope
import Theorems.hex_b6.hex_24.Thm_LoeffenRenaud2010_Bridges_actual_generator_band_product_integrable
import Theorems.hex_37.hex_f4.Thm_LoeffenRenaud2010_Bridges_right_box_jump_commutation
import Theorems.hex_77.hex_b6.Thm_LoeffenRenaud2010_Bridges_right_box_generator_inequality
import Theorems.hex_64.hex_97.Thm_LoeffenRenaud2010_Bridges_extended_generator_agrees_on_integrable_jump_residual
import Theorems.hex_10.hex_c2.Thm_LoeffenRenaud2010_Bridges_negative_jump_measure_sigma_finite
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology Interval
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (hneg : ∀ t < 0, v t=S+K*t)
    (hcont : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0))
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (hzero : S ≤ v 0)
    (hHJB : ∀ x > 0, 1 ≤ deriv v x ∧
      LoeffenRenaud2010.generatorPositiveFinite X v x ∧
      LoeffenRenaud2010.generator X v x ≤ (q*v x : ℝ))
    (e : ℝ) (he : 0 < e) :
    let w := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
    Continuous w ∧ ContDiffOn ℝ 2 w (Ioi (-e)) ∧
    (∀ x, S+K*x ≤ w x) ∧ (∀ x, w x ≤ v (x+2*e)) ∧
    (∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x) := by
  classical
  let w := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
  change Continuous w ∧ ContDiffOn ℝ 2 w (Ioi (-e)) ∧ _ ∧ _ ∧ _
  obtain ⟨_,hA,hCash,hM⟩ :=
    LoeffenRenaud2010.Bridges.affine_minorant_and_cash_contact v S K hK.le hK1 hneg hzero hcont hreg (fun x hx => (hHJB x hx).1)
  obtain ⟨hv,hI,hD,hLip,hGrowth⟩ :=
    LoeffenRenaud2010.Bridges.actual_affine_candidate_regularity v S K hneg hcont hreg hac
  have H := LoeffenRenaud2010.Bridges.right_box_average_derivatives v hv hI hD hLip e he
  have hDer (x : ℝ) (hx : x > -e) :
      HasDerivAt w ((v (x+2*e)-v (x+e))/e) x := by
    have ha : 0 < x+e := by linarith
    have hab : x+e ≤ x+2*e := by linarith
    obtain ⟨L,hL⟩ := hLip _ _ ha hab
    have hId : IntervalIntegrable (deriv v) volume (x+e) (x+2*e) :=
      hL.continuousOn.intervalIntegrable_of_Icc hab
    have hh := intervalIntegral.integral_deriv_eq_sub
      (fun z hz => hD z (ha.trans_le ((show z ∈ Icc (x+e) (x+2*e) from
        uIcc_of_le hab ▸ hz)).1)) hId
    rw [← hh]
    exact (H x hx).1
  obtain ⟨hC,hC2,hW⟩ := LoeffenRenaud2010.Bridges.right_box_approximation v hI hreg hM e he hDer
  have hWA := (LoeffenRenaud2010.Bridges.right_box_average_cash_minorant
      v S K e he hI hM hA hCash).2.1
  refine ⟨hC,hC2,hWA,hW,?_⟩
  intro x hx
  let a := x+e
  let b := x+2*e
  let n := X.ν.restrict (Iio (0 : ℝ))
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a,b]; linarith
  obtain ⟨C,hC0,hGrow⟩ := hGrowth b (ha.le.trans hab)
  obtain ⟨E,hE,hB⟩ := LoeffenRenaud2010.Bridges.actual_uniform_generator_envelope X.ν
    X.ν_integrable hm v hreg hac a b ha hab C |K| hC0 (abs_nonneg _) hGrow
  letI : SigmaFinite X.ν :=
    LoeffenRenaud2010.Bridges.negative_jump_measure_sigma_finite X.ν X.ν_Ici
      (fun δ hδ hδ₁ => (LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
          X.ν δ hδ hδ₁ X.ν_integrable hm).1)
  have hJ := LoeffenRenaud2010.Bridges.actual_generator_band_product_integrable X.ν v E hv hE x e hB
  obtain ⟨L,hL⟩ := hLip a b ha hab
  have hAC : AbsolutelyContinuousOnInterval (deriv v) a b :=
    (show LipschitzOnWith L (deriv v) (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hId : IntervalIntegrable (deriv v) volume a b := hL.continuousOn.intervalIntegrable_of_Icc hab
  have hI₂ : IntervalIntegrable (iteratedDeriv 2 v) volume a b := by
    rw [show iteratedDeriv 2 v = deriv (deriv v) by
      rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] ]
    exact hAC.intervalIntegrable_deriv
  have h0 : -e < x := by linarith
  obtain ⟨h₁,h₂⟩ := H x h0
  obtain ⟨hWi,hWj⟩ := LoeffenRenaud2010.Bridges.right_box_jump_commutation
    n v hI e he x hId hJ h₁.deriv
  let J := fun t => ∫ y, SpectrallyNegativeLevy.generatorIntegrand v t y ∂n
  have hJs : IntervalIntegrable (fun t => J (x+t)) volume e (2*e) := by
    rw [intervalIntegrable_iff,uIoc_of_le (by linarith : e ≤ 2*e)]
    exact hJ.integral_prod_left
  have hJi : IntervalIntegrable J volume a b := by
    have hShift : IntervalIntegrable (fun t => J (t+x)) volume e (2*e) := by simpa [add_comm] using hJs
    simpa only [a,b,add_comm x] using (IntervalIntegrable.comp_add_right_iff (c := x)).mp hShift
  have hH (t : ℝ) (ht : t ∈ Icc a b) : 1 ≤ deriv v t ∧ X.generator v t ≤ q*v t := by
    have ht0 := ha.trans_le ht.1
    have hIns : IntegrableOn (SpectrallyNegativeLevy.generatorIntegrand v t) (Iio (0 : ℝ)) X.ν := by
      have hJM : Measurable (SpectrallyNegativeLevy.generatorIntegrand v t) := by
        unfold SpectrallyNegativeLevy.generatorIntegrand
        exact ((hv.comp (measurable_const.add measurable_id)).sub measurable_const).sub
          ((measurable_const.mul measurable_id).mul (measurable_const.indicator measurableSet_Ioo))
      exact hE.mono' hJM.aestronglyMeasurable ((ae_restrict_mem measurableSet_Iio).mono fun y hy => hB t ht y hy)
    have hEq := (LoeffenRenaud2010.Bridges.extended_generator_agrees_on_integrable_jump_residual X v t hIns).2
    exact ⟨(hHJB t ht0).1,EReal.coe_le_coe_iff.mp (hEq ▸ (hHJB t ht0).2.2)⟩
  have Hbar := LoeffenRenaud2010.Bridges.right_box_generator_inequality
    v (deriv v) (iteratedDeriv 2 v) J X.σ X.c q e x he (hI a b) hId hI₂ hJi
      (fun t ht => (hH t ht).2) (fun t ht => (hH t ht).1)
  refine ⟨h₁.deriv.symm ▸ Hbar.1,hWi,?_⟩
  unfold SpectrallyNegativeLevy.generator
  rw [h₂,h₁.deriv]
  change X.σ^2/2*((∫ t in a..b, iteratedDeriv 2 v t)/e)+
      X.c*((∫ t in a..b, deriv v t)/e)+
      (∫ y, SpectrallyNegativeLevy.generatorIntegrand w x y ∂n) ≤ _
  rw [hWj]
  have hShift : (∫ t in e..(2*e), J (x+t)) = ∫ t in a..b, J t := by
    rw [intervalIntegral.integral_comp_add_left]
  change _ + (∫ t in e..(2*e), J (x+t))/e ≤ _
  rw [hShift]
  exact Hbar.2
