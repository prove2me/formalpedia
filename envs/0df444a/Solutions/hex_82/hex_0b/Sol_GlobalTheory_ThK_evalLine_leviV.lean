-- Prove2me | solution 1 for GlobalTheory.ThK.evalLine_leviV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:11:39.120491+00:00
-- url     : https://prove2.me/submissions/f01156dc-da15-4d58-9b0f-6bcc86f23701

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_1d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitBasisCompl
import Definitions.hex_71.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleSmallerGeometryEisenstein
import Theorems.hex_bd.hex_7e.Thm_GlobalTheory_LeviLineEval_resEtaPow_of_add_two
import Theorems.hex_75.hex_16.Thm_GlobalTheory_LeviLineEval_resEtaPow_div
import Theorems.hex_93.hex_93.Thm_GlobalTheory_LeviLineEval_isHecke_div
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_1d.hex_cd.Thm_GlobalTheory_HermPlaneCompl_isHerm_compl
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_9e.hex_af.Thm_GlobalTheory_T_adapted_plane_first_variable
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8b.hex_03.Thm_GlobalTheory_WeilExGen_exists_isWeil
import Theorems.hex_96.hex_ae.Thm_P2M_GlobalTheory_FinWeilO_IsLatRep_Heisenberg__2f799c0405e1
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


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
open GlobalTheory.LeviLineEval GlobalTheory.HermPlaneCompl
namespace GlobalTheory.ThK
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (V₂ : Spc F E a) (n₁ : ℕ) (X₁ : Spc F E n₁) (H₀ : Plane E a n₁) (j₀ j₁ : ℕ) (M₂ : Model σ X₁ G₁.W), (reS G.V V₂).IsHerm σ B (a - G.p) G.p → H₀.IsAdapted σ B (reS G.V V₂) X₁ j₀ j₁ → M₂.IsGood B.ψ → ∀ eb : Fn F a (a + b) →ₗ[ℂ] Fn F n₁ (a + b), IsEv B G₁.M M₂ H₀.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H₀.x) z} eb → ∀ (t : (AE F E)ˣ) (m₀ : UA σ G₁.V.J), IsLevi (W₁ := X₁) H₀ t 1 m₀ → ∀ Φ ∈ schA F (Fin a × Fin (a + b)), eb (om₁ (m₀, 1) Φ) = (((X.β / X.α) t : ℂ) * (((absE F E t : ℝ) ^ (((a + b : ℕ) : ℝ) / 2) : ℝ) : ℂ)) • eb Φ := by
  intro hKP F E _ _ _ _ _ σ B a b G G₁ H H' cfg X om om' om₁ om₁' T T₁ V₂ n₁ X₁ H₀ j₀ j₁ M₂ hV₂ hH₀ hM₂ eb heb t m₀ hL Φ hΦ
  obtain ⟨p₁, q₁, V₁, V₁', W₁, M₁, M₁'⟩ := G₁
  have eV : V₁ = G.V := cfg.eV
  subst eV
  have ep : p₁ = G.p := cfg.ep
  subst ep

  let M : Model σ (reS G.V V₂) W₁ := ⟨M₁.co, M₁.vac, M₁.μ, M₁.dom⟩
  have hMg : M.IsGood B.ψ := ⟨T₁.geo.hM.rat, T₁.geo.hM.vac, T₁.geo.hM.std, T₁.geo.hM.haar, T₁.geo.hM.dom⟩
  have hres : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range (X.β / X.α) (a + b) :=
    resEtaPow_div T₁.chars.resβ T₁.chars.resα
  have hW₁ : W₁.IsSkew σ B (a + b - (G.p + q₁)) (G.p + q₁) := T₁.geo.hW
  have P : IsPair B M X.β (X.β / X.α) om₁ (a - G.p) G.p (a + b - (G.p + q₁)) (G.p + q₁) :=
    ⟨T₁.base, hV₂, hW₁, hMg, T₁.chars.heckeβ, isHecke_div T₁.chars.heckeβ T₁.chars.heckeα, T₁.chars.resβ, hres, T₁.weil⟩

  have hA : a = n₁ + 2 := hH₀.rank
  have hX₁ : X₁.IsHerm σ B (a - G.p - 1) (G.p - 1) := isHerm_compl T₁.base hV₂ hH₀
  have hresβ : ResEtaPow (Units.map (algebraMap F (AF F)).toMonoidHom).range X.β n₁ := by
    have h := T₁.chars.resβ
    rw [hA] at h
    exact resEtaPow_of_add_two h
  obtain ⟨om₂, hom₂⟩ := GlobalTheory.WeilExGen.exists_isWeil hKP.base F E σ B T₁.base n₁ (a + b) X₁ W₁ _ _ _ _ hX₁ hW₁ M₂ hM₂ X.β (X.β / X.α)
    T₁.chars.heckeβ (isHecke_div T₁.chars.heckeβ T₁.chars.heckeα) hresβ hres
  have P₂ : IsPair B M₂ X.β (X.β / X.α) om₂ (a - G.p - 1) (G.p - 1) (a + b - (G.p + q₁)) (G.p + q₁) :=
    ⟨T₁.base, hX₁, hW₁, hM₂, T₁.chars.heckeβ, isHecke_div T₁.chars.heckeβ T₁.chars.heckeα, hresβ, hres, hom₂⟩
  have heb' : IsEv B M M₂ H₀.ι 1 {u | ∃ z, u = Matrix.vecMulVec (incV F H₀.x) z} eb :=
    ⟨heb.maps, heb.Heisenberg₂, heb.inv, heb.loc⟩
  have key := (GlobalTheory.T.adapted_plane_first_variable hKP.base F E σ B a (a + b) (reS G.V V₂) W₁ M X.β (X.β / X.α) om₁ _ _ _ _ P n₁ X₁ H₀ j₀ j₁
    M₂ om₂ _ _ hH₀ P₂).2 eb heb' 1 t 1 m₀ hL 1 (Subgroup.one_mem _) Φ hΦ
  rw [show om₂ (1, 1) = 1 from map_one om₂, Module.End.one_apply] at key
  erw [one_mul] at key
  exact key
end GlobalTheory.ThK
