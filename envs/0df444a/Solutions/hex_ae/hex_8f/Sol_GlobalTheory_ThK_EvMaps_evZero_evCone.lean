-- Prove2me | solution 1 for GlobalTheory.ThK.EvMaps.evZero_evCone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:49:12.897979+00:00
-- url     : https://prove2.me/submissions/ee4d0c0a-3adf-4ac0-b798-06c8220930ce

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenIntertwinerModelsStatement
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelSkewPlaneStatement
import Definitions.hex_1f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedModelTwoPlanesStatement
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTwoPlanesStatement
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueStatement
import Definitions.hex_24.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroCone
import Theorems.hex_c2.hex_8d.Thm_GlobalTheory_ThK_EvMaps_vac_mem_SB
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_ThK_EvMaps_isEv_comp
import Theorems.hex_47.hex_e7.Thm_GlobalTheory_ThK_EvMaps_polData_map
import Theorems.hex_bf.hex_1c.Thm_GlobalTheory_ThK_EvMaps_map_eq_of_smul
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_9e.hex_70.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_skew
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_76.hex_a9.Thm_GlobalTheory_BigCell_skew
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_28.hex_0c.Thm_GlobalTheory_T_eigen_intertwiner_skew_plane_unique
import Theorems.hex_48.hex_a1.Thm_GlobalTheory_T_eigen_intertwiner_two_planes
import Theorems.hex_fd.hex_3a.Thm_GlobalTheory_T_exists_adapted_model_skew_plane
import Theorems.hex_7f.hex_d1.Thm_GlobalTheory_T_exists_adapted_model_two_planes
import Theorems.hex_5a.hex_2a.Thm_GlobalTheory_T_exists_eigen_intertwiner_models
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvMaps
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.EvMaps
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.EvZero ∧ GlobalTheory.ThK.EvCone := by
  intro hK
  refine ⟨?_, ?_⟩
  · intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP d₁ X₁ W₁ H' i₀ i₁ M₁ hX hH hM₁
    subst X₁
    obtain ⟨Ma, e₂, hMa, h₂, ei₂, ev₂, hP₂, hv₂, hl₂⟩ :=
      GlobalTheory.T.exists_adapted_model_skew_plane hK F E σ B n d d₁ r s r' s' i₀ i₁ X W W₁ H' M M₁ hP.base hP.herm hP.skew hP.good hH hM₁
    obtain ⟨e₁, h₁, ei₁, ev₁, hs₁, hP₁, hv₁, hl₁⟩ :=
      GlobalTheory.T.exists_eigen_intertwiner_models hK F E σ B n d r s r' s' X W M Ma hP.base hP.herm hP.skew hP.good hMa
    have hE := isEv_comp h₁ ei₁ ev₁ hs₁ hv₁ hl₁ h₂
    have hmap : (PolData B M).map (e₂ ∘ₗ e₁) = PolData B M₁ := by
      rw [Submodule.map_comp, polData_map B M Ma (vac_mem_SB hP.good) e₁ ei₁ ev₁ hP₁ hv₁ hl₁,
        polData_map B Ma M₁ (vac_mem_SB hMa) e₂ ei₂ ev₂ hP₂ hv₂ hl₂]
    refine ⟨⟨_, hE⟩, fun e he => ?_⟩
    obtain ⟨c, hc, hce⟩ :=
      GlobalTheory.T.eigen_intertwiner_skew_plane_unique hK F E σ B n d d₁ r s r' s' i₀ i₁ X W W₁ H' M M₁ hP.base hP.herm hP.skew hP.good hH hM₁ _ e hE he
    rw [← hmap]
    exact map_eq_of_smul hc hce
  · intro F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hP n₁ d₁ X₁ W₁ H H' i₀ i₁ j₀ j₁ M₁ hH hH' hM₁
    refine ⟨?_, ?_⟩
    · obtain ⟨Ma, e₂, hMa, h₂⟩ :=
        GlobalTheory.T.exists_adapted_model_two_planes hK F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hP.base hP.herm hP.skew hP.good hH hH' hM₁
      obtain ⟨e₁, h₁, ei₁, ev₁, hs₁, -, hv₁, hl₁⟩ :=
        GlobalTheory.T.exists_eigen_intertwiner_models hK F E σ B n d r s r' s' X W M Ma hP.base hP.herm hP.skew hP.good hMa
      exact ⟨_, isEv_comp h₁ ei₁ ev₁ hs₁ hv₁ hl₁ h₂⟩
    · obtain ⟨Ma, e₂, hMa, h₂⟩ :=
        GlobalTheory.T.eigen_intertwiner_two_planes hK F E σ B n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ X W X₁ W₁ H H' M M₁ hP.base hP.herm hP.skew hP.good hH hH' hM₁
      obtain ⟨e₁, h₁, ei₁, ev₁, hs₁, -, hv₁, hl₁⟩ :=
        GlobalTheory.T.exists_eigen_intertwiner_models hK F E σ B n d r s r' s' X W M Ma hP.base hP.herm hP.skew hP.good hMa
      exact ⟨_, isEv_comp h₁ ei₁ ev₁ hs₁ hv₁ hl₁ h₂⟩
end GlobalTheory.ThK.EvMaps
