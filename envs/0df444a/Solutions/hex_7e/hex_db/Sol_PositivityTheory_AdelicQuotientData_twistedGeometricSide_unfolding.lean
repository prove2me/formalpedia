-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.twistedGeometricSide_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:04:08.217488+00:00
-- url     : https://prove2.me/submissions/572f9252-414f-4157-99ad-2da71fa4bd8a

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_bd.hex_e7.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_wtA
import Theorems.hex_d2.hex_b3.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_hypB
import Theorems.hex_f2.hex_64.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_hypA
import Theorems.hex_05.hex_75.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_lintegral_rhoB
import Theorems.hex_00.hex_a4.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_integral_rhoB
import Theorems.hex_76.hex_dc.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_lintegral_rhoA
import Theorems.hex_cc.hex_d7.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_integral_rhoA
import Theorems.hex_5e.hex_e8.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_inv_sq
import Theorems.hex_0d.hex_0e.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_inv_prod
import Theorems.hex_37.hex_6b.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_int_mul
import Theorems.hex_e4.hex_bd.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_parseval
import Theorems.hex_e5.hex_2a.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_bessel
import Theorems.hex_56.hex_2c.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_sf_B
import Theorems.hex_85.hex_44.Thm_PositivityTheory_AdelicQuotientData_WeightCoefficients_sf_A
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_69.Thm_GlobalTheory_FockCompare_ThetaCont_continuous_conj
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_4f.hex_7e.Thm_GlobalTheory_RealWeil_lintegral_rhoB
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
namespace PositivityTheory.AdelicQuotientData
theorem _root_.solution : Q1 → Q2 → N0 → N3 → CosetIntegralParabolic → OneMoreAdelicColumn → P0 → P1 → P2 → U1 := by
  intro hQ1 hQ2 hN0 hN3 hN4a hN4b hP0 hP1 hP2
  intro E _ _ _ k μ _ ψ hψ m hm1 hmk β hβ
  haveI : Countable (RowT E k m) := (hN0 E k m hm1 hmk.le).2.2.2.2.2.2.1
  have hPm := (hN3 E k).1 m hmk
  have hPm1 := (hN3 E k).1 (m - 1) (by omega)
  haveI := hPm.1
  haveI := hPm1.1
  haveI := WeightCoefficients.sf_A (E := E) (k := k) m
  haveI := WeightCoefficients.sf_B (E := E) (k := k) m
  have hwA := WeightCoefficients.wtA hN0 hN3 hN4a hN4b hm1 hmk hβ
  have hA : ∀ f, Pre ψ m f → ∫⁻ g, ‖colT ψ m f g‖ₑ ^ 2 ∂μ.withDensity (WeightCoefficients.bA m β) ≤
      ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ.withDensity β := by
    intro f hf
    have hcf : Pre ψ (m - 1) (colT ψ m f) := (hP1 E k ψ hψ m hm1 hmk f hf).1
    rw [hQ1 (GA E k) μ (nuP E k (m - 1)) (WeightCoefficients.rhoA m) (WeightCoefficients.HS (m - 1)) (WeightCoefficients.bA m β) β hPm1.2.1 hPm1.2.2 hwA hβ.1
        (WeightCoefficients.hypA hN0 hN3 hN4a hN4b hm1 hmk hβ) (fun g => ‖colT ψ m f g‖ₑ ^ 2)
        (hcf.cont.measurable.enorm.pow_const 2) (WeightCoefficients.inv_sq hP2 hψ hcf),
      hQ1 (GA E k) μ (nuP E k m) (WeightCoefficients.rhoB m) (WeightCoefficients.HS m) β β hPm.2.1 hPm.2.2 hβ hβ.1
        (WeightCoefficients.hypB hN3 hN4b hmk hβ) (fun g => ‖f g‖ₑ ^ 2) (hf.cont.measurable.enorm.pow_const 2) (WeightCoefficients.inv_sq hP2 hψ hf)]
    refine lintegral_mono fun g => ?_
    rw [WeightCoefficients.lintegral_rhoA (hcf.cont.measurable.enorm.pow_const 2),
      WeightCoefficients.lintegral_rhoB (hf.cont.measurable.enorm.pow_const 2)]
    exact WeightCoefficients.bessel hP0 hP1 hψ hm1 hmk hf g
  refine ⟨WeightCoefficients.bA m β, hwA, hA, ?_⟩
  intro f φ hf hφ hf2 hφ2
  have hφp : Pre ψ m φ := (hP2 E k ψ hψ).2.2.2.2.2.1 m φ hφ
  have hcf : Pre ψ (m - 1) (colT ψ m f) := (hP1 E k ψ hψ m hm1 hmk f hf).1
  have hcφ : Pre ψ (m - 1) (colT ψ m φ) := (hP1 E k ψ hψ m hm1 hmk φ hφp).1
  have c1 : Continuous fun g => f g * conj (φ g) := hf.cont.mul (Complex.continuous_conj.comp hφp.cont)
  have c2 : Continuous fun g => colT ψ m f g * conj (colT ψ m φ g) :=
    hcf.cont.mul (Complex.continuous_conj.comp hcφ.cont)
  have hb := (hQ2 (GA E k) μ (nuP E k m) (WeightCoefficients.rhoB m) (WeightCoefficients.HS m) β β hPm.2.1 hPm.2.2 hβ hβ.1
    (WeightCoefficients.hypB hN3 hN4b hmk hβ) (fun g => f g * conj (φ g)) c1.measurable (WeightCoefficients.inv_prod hP2 hψ hf hφp)
    (WeightCoefficients.int_mul hf.cont hφp.cont hf2 hφ2)).2
  have ha := (hQ2 (GA E k) μ (nuP E k (m - 1)) (WeightCoefficients.rhoA m) (WeightCoefficients.HS (m - 1)) (WeightCoefficients.bA m β) β hPm1.2.1 hPm1.2.2 hwA
    hβ.1 (WeightCoefficients.hypA hN0 hN3 hN4a hN4b hm1 hmk hβ) (fun g => colT ψ m f g * conj (colT ψ m φ g)) c2.measurable
    (WeightCoefficients.inv_prod hP2 hψ hcf hcφ)
    (WeightCoefficients.int_mul hcf.cont hcφ.cont ((hA f hf).trans_lt hf2) ((hA φ hφp).trans_lt hφ2))).2
  rw [hb, ha]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have H := WeightCoefficients.parseval hP0 hP1 hψ hm1 hmk hf hφ hφp g
  exact (WeightCoefficients.integral_rhoB c1 g).trans (H.tsum_eq.symm.trans (WeightCoefficients.integral_rhoA c2 g H.summable).symm)
end PositivityTheory.AdelicQuotientData
