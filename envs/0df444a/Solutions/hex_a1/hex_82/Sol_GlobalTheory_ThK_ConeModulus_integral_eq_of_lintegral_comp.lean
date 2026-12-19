-- Prove2me | solution 1 for GlobalTheory.ThK.ConeModulus.integral_eq_of_lintegral_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T23:13:35.832415+00:00
-- url     : https://prove2.me/submissions/30c7a284-f7a9-4738-9cec-bf95cab8a226

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_54.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationLocalIntertwiner
import Definitions.hex_c4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatibleStatement
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryConstantTermStatement
import Definitions.hex_08.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleRestrictionHermitianAdaptedPlaneStatement
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationNonvanishing
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c6.hex_eb.Thm_GlobalTheory_BigCell_e1
import Theorems.hex_6d.hex_a8.Thm_GlobalTheory_BigCell_e2
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_34.hex_21.Thm_GlobalTheory_TauLat_integral_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeModulus
namespace GlobalTheory.ThK.ConeModulus
theorem _root_.solution {X : Type} [MeasurableSpace X] (ν : Measure X) (f f' : X → ℂ) (c : ℝ) (hc : 0 < c)
    (hf : AEMeasurable f ν) (hf' : AEMeasurable f' ν)
    (h : ∀ ψ : ℂ → ENNReal, Measurable ψ → ENNReal.ofReal c * ∫⁻ x, ψ (f' x) ∂ν = ∫⁻ x, ψ (f x) ∂ν) :
    (c : ℂ) * ∫ x, f' x ∂ν = ∫ x, f x ∂ν := by
  have hmap : ν.map f = ENNReal.ofReal c • ν.map f' := by
    ext s hs
    have hψ : Measurable (s.indicator (1 : ℂ → ENNReal)) := measurable_one.indicator hs
    have h1 := h _ hψ
    rw [← lintegral_map' hψ.aemeasurable hf', ← lintegral_map' hψ.aemeasurable hf,
      lintegral_indicator_one hs, lintegral_indicator_one hs] at h1
    rw [Measure.smul_apply, smul_eq_mul, h1]
  have e1 : ∫ x, f x ∂ν = ∫ z, z ∂(ν.map f) := (integral_map hf aestronglyMeasurable_id).symm
  have e2 : ∫ x, f' x ∂ν = ∫ z, z ∂(ν.map f') := (integral_map hf' aestronglyMeasurable_id).symm
  rw [e1, e2, hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]
end GlobalTheory.ThK.ConeModulus
