-- Prove2me | solution 1 for GlobalTheory.SW.Repro.exists_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:19:13.761188+00:00
-- url     : https://prove2.me/submissions/98ed5468-d190-4463-88ce-8a83f8cbcd58

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_f8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LowestWeightFunctionMulEq
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_72.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlabStatement
import Definitions.hex_19.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighestStatement
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Theorems.hex_2c.hex_ec.Thm_GlobalTheory_SW_Repro_setIntegral_comp_of_stable
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_ea.hex_03.Thm_GlobalTheory_differentiableOn_integral_of_holomorphic_of_continuousOn
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Repro
namespace GlobalTheory.SW.Repro
theorem _root_.solution {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V]
    [BorelSpace V] (ν : Measure V) [SFinite ν] {U S : Set V} (hU : IsOpen U) (hS : IsOpen S)
    (hSU : S ⊆ U) (A : K → V → V) (hA : Continuous (Function.uncurry A))
    (hAd : ∀ t, Differentiable ℂ (A t)) (hmul : ∀ s t x, A (t * s) x = A t (A s x))
    (hAU : ∀ t x, x ∈ U → A t x ∈ U) (hAS : ∀ t x, A t x ∈ S ↔ x ∈ S)
    (hν : ∀ t, MeasurePreserving (A t) ν ν) (χ : K → ℂ) (hχ : Continuous χ)
    (hχ1 : ∀ t, ‖χ t‖ = 1) (hχm : ∀ s t, χ (t * s) = χ t * χ s)
    (k F : V → ℂ) (hk : IntegrableOn k S ν) (hkA : ∀ t, ∀ x ∈ S, k (A t x) * χ t = k x)
    (hF : DifferentiableOn ℂ F U) (C : ℝ) (hC : ∀ x ∈ S, ‖F x‖ ≤ C) :
    ∃ G : V → ℂ, DifferentiableOn ℂ G U ∧ (∀ s x, G (A s x) = χ s * G x) ∧
      (∀ x y c, (∀ t, F (A t y) = c * F (A t x)) → G y = c * G x) ∧
      (∀ x, (∀ t, F (A t x) = χ t * F x) → G x = F x) ∧
      ∫ x in S, k x * G x ∂ν = ∫ x in S, k x * F x ∂ν := by
  borelize K
  have : SecondCountableTopology V := by
    have : ProperSpace V := FiniteDimensional.proper ℂ V
    infer_instance
  let μ : Measure K := (Measure.haarMeasure ⊤).inv
  have hp : IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) :=
    ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts K))⟩
  have hp' : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  have hχ0 : ∀ t, χ t ≠ 0 := fun t h => by simpa [h] using hχ1 t
  have hcont : ContinuousOn (Function.uncurry fun t x => (χ t)⁻¹ * F (A t x)) (Set.univ ×ˢ U) := by
    refine ContinuousOn.mul ?_ ?_
    · exact ((hχ.inv₀ hχ0).comp continuous_fst).continuousOn
    · exact hF.continuousOn.comp hA.continuousOn fun p hp => hAU _ _ hp.2
  refine ⟨fun x => ∫ t, (χ t)⁻¹ * F (A t x) ∂μ, ?_, fun s x => ?_, fun x y c h => ?_,
    fun x h => ?_, ?_⟩
  · exact (differentiableOn_integral_of_holomorphic_of_continuousOn (μ := μ) hU hcont fun t =>
      (hF.comp (hAd t).differentiableOn fun x hx => hAU t x hx).const_mul _).1
  · have h := integral_mul_right_eq_self (μ := μ) (fun t => (χ t)⁻¹ * F (A t x)) s
    simp only
    rw [← h, ← integral_const_mul]
    congr 1
    funext t
    rw [hmul, hχm]
    have := hχ0 s
    field_simp
  · simp only
    rw [← integral_const_mul]
    congr 1
    funext t
    rw [h]; ring
  · simp only [h, ← mul_assoc, inv_mul_cancel₀ (hχ0 _), one_mul]
    simp
  · have hint : Integrable (Function.uncurry fun x t => k x * ((χ t)⁻¹ * F (A t x)))
        ((ν.restrict S).prod μ) := by
      have h1 : Integrable (fun p : V × K => k p.1) ((ν.restrict S).prod μ) := hk.comp_fst μ
      have e : (ν.restrict S).prod μ = (ν.prod μ).restrict (S ×ˢ Set.univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hm : MeasurableSet (S ×ˢ (Set.univ : Set K)) := hS.measurableSet.prod MeasurableSet.univ
      suffices h3 : Integrable (fun p : V × K => k p.1 * ((χ p.2)⁻¹ * F (A p.2 p.1)))
        ((ν.restrict S).prod μ) from h3
      refine h1.mul_bdd (c := C) ?_ ?_
      · rw [e]
        refine ContinuousOn.aestronglyMeasurable ?_ hm
        refine ContinuousOn.mul ?_ ?_
        · exact ((hχ.inv₀ hχ0).comp continuous_snd).continuousOn
        · exact hF.continuousOn.comp (f := fun p : V × K => A p.2 p.1)
            (hA.comp continuous_swap).continuousOn fun p hp => hAU _ _ (hSU hp.1)
      · rw [e]
        refine ae_restrict_of_forall_mem hm fun p hp => ?_
        rw [norm_mul, norm_inv, hχ1, inv_one, one_mul]
        exact hC _ ((hAS _ _).2 hp.1)
    have hkF : AEStronglyMeasurable (fun x => k x * F x) (ν.restrict S) :=
      hk.aestronglyMeasurable.mul
        ((hF.continuousOn.mono hSU).aestronglyMeasurable hS.measurableSet)
    simp only [← integral_const_mul]
    rw [integral_integral_swap hint]
    have h2 : ∀ t, ∫ x in S, k x * ((χ t)⁻¹ * F (A t x)) ∂ν = ∫ x in S, k x * F x ∂ν := by
      intro t
      rw [← setIntegral_comp_of_stable hS.measurableSet (hν t) (hAS t) hkF]
      refine setIntegral_congr_fun hS.measurableSet fun x hx => ?_
      beta_reduce
      rw [← hkA t x hx]
      have := hχ0 t
      field_simp
    simp [h2]
end GlobalTheory.SW.Repro
