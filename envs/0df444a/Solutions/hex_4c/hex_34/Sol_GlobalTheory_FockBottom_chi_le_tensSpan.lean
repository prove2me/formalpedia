-- Prove2me | solution 1 for GlobalTheory.FockBottom.chi_le_tensSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:31:55.998643+00:00
-- url     : https://prove2.me/submissions/3fe64e51-82c9-414d-b286-2b8397df5427

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JmConjTranspose
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixPartEqBotOfLt
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Definitions.hex_ad.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealFrameExistsStatement
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineFirstStatement
import Definitions.hex_f6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineSecondStatement
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedRealLineThirdStatement
import Definitions.hex_80.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSupStatement
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_68.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartInvariantSubmoduleDenseStatement
import Definitions.hex_5e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartLeFixedPartImageStatement
import Definitions.hex_66.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeLeFixedDegreeStatement
import Definitions.hex_ae.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanThetaPolynomialLiftExistsStatement
import Definitions.hex_0c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanPolynomialTensorCharacterStatement
import Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzeroStatement
import Definitions.hex_3d.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpanStatement
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
import Theorems.hex_f4.hex_8d.Thm_GlobalTheory_FockBottom_tprod_ne_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_86.hex_5d.Thm_GlobalTheory_FockLowDeg_lowerDeg
import Theorems.hex_8a.hex_e4.Thm_GlobalTheory_FockVac_atPl_tprod
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_19.hex_8c.Thm_GlobalTheory_KFixIrr_mem_chiOne
import Theorems.hex_4f.hex_0d.Thm_GlobalTheory_KFixIrr_mem_chiPart
import Theorems.hex_5b.hex_09.Thm_GlobalTheory_KFixIrr_mem_lowOne
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_KFixIrr_tprod_mem_degLE
import Theorems.hex_f7.hex_ac.Thm_GlobalTheory_KFixIrr_tprod_mem_tensSpan
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_df.hex_7a.Thm_GlobalTheory_RealLift_DConst_atPl_tprod
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_RealLift_PolRangePf_atPl_tprod
import Theorems.hex_de.hex_ba.Thm_GlobalTheory_RealLift_atPl_tprod
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_88.hex_2c.Thm_GlobalTheory_T_character_part_tensor_span
import Theorems.hex_77.hex_9c.Thm_GlobalTheory_T_lowest_degree_component_nonzero
import Theorems.hex_4a.hex_22.Thm_GlobalTheory_TensIrr_atPl_tprod
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge
open GlobalTheory GlobalTheory.FockBottom
open GlobalTheory.KFixIrr
namespace GlobalTheory.FockBottom
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ} (x : ι → ℚ) (hPR : P ≤ R) (hQS : Q ≤ S)
    (k k' : ι → ℕ) (hk : ∀ w, 0 < k w) (hk' : ∀ w, 0 < k' w) (ek : ∀ w, x w - cPair R S = k w)
    (ek' : ∀ w, x w + cPair R S = k' w) (m : ℕ) (hm : ∀ m' < m, chiPart ι P Q R S x ⊓ degLE ι P Q R S m' = ⊥) :
    chiPart ι P Q R S x ⊓ degLE ι P Q R S m ≤ tensSpan fun w => lowOne P Q R S (x w) (P * k w + Q * k' w) := by
  have hmD : m ≤ ∑ w, (P * k w + Q * k' w) := by
    by_contra hlt
    choose v hv hv0 using fun w => Submodule.exists_mem_ne_zero_of_ne_bot
      (GlobalTheory.T.lowest_degree_component_nonzero P Q R S (x w) (k w) (k' w) hPR hQS (hk w) (hk' w) (ek w) (ek' w))
    refine tprod_ne_zero v hv0 ((Submodule.eq_bot_iff _).1 (hm _ (not_le.1 hlt)) _ ⟨?_, tprod_mem_degLE v ?_⟩)
    · rw [SetLike.mem_coe, mem_chiPart]
      intro w X hX
      rw [GlobalTheory.TensIrr.atPl_tprod, (mem_chiOne _ _).1 ((mem_lowOne _ _ _).1 (hv w)).1 X hX, MultilinearMap.map_update_smul,
        Function.update_eq_self]
    · exact Finset.sum_le_sum fun w _ => ((mem_lowOne _ _ _).1 (hv w)).2
  intro T hT
  refine (Submodule.span_le.2 ?_) (GlobalTheory.T.character_part_tensor_span ι P Q R S x _ T hT)
  rintro _ ⟨g, hg, hs, rfl⟩
  by_cases h0 : ∃ w, g w = 0
  · obtain ⟨w, hw⟩ := h0
    rw [MultilinearMap.map_coord_zero _ w hw]
    exact Submodule.zero_mem _
  push Not at h0
  have hle : ∀ w, P * k w + Q * k' w ≤ (g w).totalDegree := fun w =>
    GlobalTheory.FockLowDeg.lowerDeg P Q R S (x w) (k w) (k' w) (ek w) (ek' w) (g w) (hg w) (h0 w)
  have heq : ∑ w, (P * k w + Q * k' w) = ∑ w, (g w).totalDegree :=
    le_antisymm (Finset.sum_le_sum fun w _ => hle w) (hs.trans hmD)
  exact tprod_mem_tensSpan _ g fun w => (mem_lowOne _ _ _).2
    ⟨hg w, ((Finset.sum_eq_sum_iff_of_le (fun w _ => hle w)).1 heq w (Finset.mem_univ w)).symm.le⟩
end GlobalTheory.FockBottom
