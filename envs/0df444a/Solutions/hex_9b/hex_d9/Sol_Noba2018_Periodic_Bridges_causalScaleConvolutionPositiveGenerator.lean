-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalScaleConvolutionPositiveGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:57:37.963734+00:00
-- url     : https://prove2.me/submissions/946ebb82-c58b-44dd-9bba-dd6d08cb8c8f

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
import Theorems.hex_eb.hex_0a.Thm_Noba2018_Periodic_Bridges_causalConvolutionSecondDerivative
import Theorems.hex_60.hex_c3.Thm_Noba2018_Periodic_Bridges_causalConvolutionGaussianJet
import Theorems.hex_68.hex_18.Thm_Noba2018_Periodic_Bridges_causalConvolutionFixedWindow
import Theorems.hex_85.hex_f1.Thm_Noba2018_Periodic_Bridges_causalPrimitiveJumpCommute
import Theorems.hex_07.hex_5b.Thm_Noba2018_Periodic_Bridges_causalPrimitiveGeneratorCommute
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_3e.hex_d4.Thm_Noba2018_Periodic_Bridges_firstScalePrimitiveNoStanding
import Theorems.hex_b8.hex_0c.Thm_AvramDividend_Classical_avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv
import Theorems.hex_20.hex_b1.Thm_AvramDividend_Classical_scaleFunction_zero_origin_gaussian_without_standing
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : RiskModel L) (d : ℝ) (hd : 0 < d)
    (V : ℝ → ℝ) (hV : IsScaleFunction L d V) (hVC : ContDiffOn ℝ 1 V (Ioi 0))
    (ρ ρ' : ℝ → ℝ) (hρM : Measurable ρ) (hρn : ∀ t ≥ 0, 0 ≤ ρ t)
    (hρ : ∀ t ≥ 0, HasDerivAt ρ (ρ' t) t) (hρ' : ContinuousOn ρ' (Ici 0))
    (s : ℝ) (hs : 0 < s) :
    let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x, ρ u*Wbar V (x-u)
    L.GeneratorIntegrable C s ∧ discountedGenerator L d C s = ∫ u in Ioo (0:ℝ) s, ρ u := by
  dsimp only
  let U := Wbar V
  let C (x : ℝ) := ∫ u in Ioo (0:ℝ) x, ρ u*U (x-u)
  let μ : Measure ℝ := volume.restrict (Ioo 0 s)
  let k := L.σ^2/2
  letI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  obtain ⟨hC,hC0,hC1,hC2⟩ := Noba2018.Periodic.Bridges.causalScaleConvolutionRegularity
    V ρ ρ' hV.1 hV.2.1 hV.2.2.2.1 hV.2.2.1 hρ hρ'
  have hCI := Noba2018.Periodic.Bridges.generatorIntegrableOfPositiveSmoothness L C
    (fun t ht => hC0 t ht.le) hC.continuousOn
    ⟨fun _ => hC2.of_le (by norm_num),fun _ => hC2⟩ s hs
  obtain ⟨hVm,hVn,hU0,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal V hV.1 hV.2.1 hV.2.2.2.1
  obtain ⟨hU,hD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives V
    hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hUzero (t : ℝ) (ht : t ≤ 0) : U t = 0 := by
    rcases ht.lt_or_eq with ht | ht
    · exact hU0 t ht
    · simp [ht,U,Wbar]
  have hUD (t : ℝ) (ht : 0 < t) : deriv U t = V t := (hD t ht.ne').deriv
  have hU2 (t : ℝ) (ht : 0 < t) : iteratedDeriv 2 U t = deriv V t :=
    avram_wave4_p2_scale_primitive_second_deriv_eq_W_deriv L d V hV t ht
  have hR : ContinuousOn ρ (Ici 0) := fun t ht => (hρ t ht).continuousAt.continuousWithinAt
  have hFixed := Noba2018.Periodic.Bridges.causalConvolutionFixedWindow U ρ s hU hUzero hR hs
  have hDom : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) s := ae_restrict_mem measurableSet_Ioo
  have hR' : ContinuousOn ρ (Icc 0 s) := hR.mono (fun _ hu => hu.1)
  have hV' (t : ℝ) (ht : 0 < t) : HasDerivAt V (deriv V t) t :=
    ((hVC.differentiableOn_one t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hV'I : IntervalIntegrable (deriv V) volume 0 s := by
    apply MonotoneOn.intervalIntegrable_deriv
    rw [uIcc_of_le hs.le]
    exact hV.2.2.2.1.mono fun _ ht => ht.1
  have hV'Flip : IntervalIntegrable (fun u => deriv V (s-u)) volume 0 s := by
    simpa only [sub_self,sub_zero] using (hV'I.comp_sub_left s).symm
  have hVI : Integrable (fun u => ρ u*V (s-u)) μ := by
    have hc : ContinuousOn (fun u => ρ u*V (s-u)) (Icc 0 s) :=
      hR'.mul (hV.2.2.1.comp (continuous_const.sub continuous_id).continuousOn
        (fun u hu => sub_nonneg.mpr hu.2))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI₀ : Integrable (fun u => ρ u*U (s-u)) μ := by
    simpa only [μ,IntegrableOn,add_zero] using (hFixed 0 le_rfl).1
  have hEder : (fun u => ρ u*V (s-u)) =ᵐ[μ] (fun u => ρ u*deriv U (s-u)) := by
    filter_upwards [hDom] with u hu
    change ρ u*V (s-u) = ρ u*deriv U (s-u)
    rw [hUD _ (sub_pos.mpr hu.2)]
  have hI₁ : Integrable (fun u => ρ u*deriv U (s-u)) μ :=
    hVI.congr hEder
  have hE₁ : deriv C s = ∫ u, ρ u*deriv U (s-u) ∂μ := by
    rw [(hC1 s hs).deriv]
    exact integral_congr_ae hEder
  have hE₂ : (fun u => ρ u*(k*deriv V (s-u))) =ᵐ[μ]
      fun u => ρ u*(k*iteratedDeriv 2 U (s-u)) :=
    hDom.mono fun u hu => by
      change ρ u*(k*deriv V (s-u)) = ρ u*(k*iteratedDeriv 2 U (s-u))
      rw [hU2 _ (sub_pos.mpr hu.2)]
  have hI₂ : Integrable (fun u => ρ u*(k*iteratedDeriv 2 U (s-u))) μ := by
    have hI : IntervalIntegrable (fun u => ρ u*(k*deriv V (s-u))) volume 0 s :=
      (hV'Flip.const_mul k).continuousOn_mul (by simpa only [uIcc_of_le hs.le] using hR')
    have I : IntegrableOn (fun u => ρ u*(k*deriv V (s-u))) (Ioo 0 s) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.le).1 hI |>.mono_set Ioo_subset_Icc_self
    exact I.congr hE₂
  have hj₂ : k*iteratedDeriv 2 C s = ∫ u, ρ u*(k*iteratedDeriv 2 U (s-u)) ∂μ := by
    have hSecond := Noba2018.Periodic.Bridges.causalConvolutionSecondDerivative C V ρ ρ'
      hV.2.2.1 hρ hρ' hC1 s hs
    have H := Noba2018.Periodic.Bridges.causalConvolutionGaussianJet C V (deriv V) ρ ρ'
      s k hs hSecond (fun hk => by
        have hσ : 0 < L.σ := lt_of_le_of_ne L.σ_nonneg (fun e => hk (by simp [k,← e]))
        exact ⟨scaleFunction_zero_origin_gaussian_without_standing L d hd V hV hσ,
          hV.2.2.1.mono (fun _ ht => ht.1),fun _ ht => hV' _ ht.1,hV'I,
          hR',fun _ ht => hρ _ ht.1.le,hρ'.mono (fun _ ht => ht.1)⟩)
    exact H.trans (integral_congr_ae hE₂)
  have hSign := (Noba2018.Periodic.Bridges.scalePrimitiveJumpSign V hVm hVn hUD).2
  obtain ⟨hB,hB'⟩ := Noba2018.Periodic.Bridges.causalPrimitiveJumpCommute L s U C ρ
    hU.measurable hρM (fun u hu => hρn u hu.1.le)
    (fun y hy => (hFixed y hy).1) hI₁ (fun y hy => (hFixed y hy).2) hE₁ hCI hSign
  have hForce := Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding L hL d hd V hV hVC
  exact ⟨hCI,Noba2018.Periodic.Bridges.causalPrimitiveGeneratorCommute L d s U C ρ
    hI₂ hI₁ hI₀ hj₂ hE₁ (by rfl) hB hB' hForce⟩
