-- Prove2me | solution 1 for GlobalTheory.KeyFam.SameLam.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:06:53.206752+00:00
-- url     : https://prove2.me/submissions/a8a235b4-c0ba-4c2b-8b42-c07755a8fe88

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueKnownOfTwoTorsionTranslateStatement
import Definitions.hex_82.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PotentiallyKnownOfSameLambdaBundle
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_0b.hex_5e.Thm_GlobalTheory_KeyFam_SameLam_isProd_transl
import Theorems.hex_95.hex_72.Thm_GlobalTheory_KeyFam_SameLam_sq_eq_one_iff
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_KeyFam_SameLam_exists_polPB
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_37.hex_b6.Thm_GlobalTheory_KeyFam_PolPB_lamIs
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_14.hex_cd.Thm_GlobalTheory_T_exists_twoTorsion_translate_same_lambdaBundle
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_23.hex_83.Thm_GlobalTheory_ZM_SiegPull_isSquare_comp
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_ZM_SiegPull_isSquare_tensor
import Theorems.hex_f0.hex_32.Thm_GlobalTheory_ZM_SiegPull_isSquare_unique
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_ZM_SiegPull_lbIso_pull_comp
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.KeyFam GlobalTheory.KeyFam.SameLam
open GlobalTheory.ZM.SiegPull
namespace GlobalTheory.KeyFam.SameLam
theorem _root_.solution (hL : Out.Laws) {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] (σ : K →+* Ω)
    (Q P : Out.PolAV (Sp K)) (e : P.A ≅ Q.A) [IsMonHom e.hom] (hl : LamIs P.A P.L Q.A (abelian₂ Q.A Q.L) e.hom.left) :
    ∃ (p : Sp Ω ⟶ Q.A.left) (X : Over (Sp Ω)) (ψ : X.left ⟶ P.A.left) (w : X.left ⟶ Q.A.left),
      p ≫ Q.A.hom = spMap σ ∧ IsProd Q.A p p (spMap σ ≫ eSec Q.A) ∧ IsPullback ψ X.hom P.A.hom (spMap σ) ∧
      IsProd Q.A (X.hom ≫ p) (ψ ≫ e.hom.left) w ∧ LBIso (P.L.pull ψ) (Q.L.pull w) := by
  obtain ⟨Q', χ, hχ⟩ := exists_polPB Q σ
  obtain ⟨P', ψ, hψ⟩ := exists_polPB P σ
  obtain ⟨e', hm, he'⟩ := grpPullback_iso
    ((hψ.1.comp (isGrpPullback_of_iso e)).congr (Category.comp_id _) rfl) hχ.1
  have lQ : (abelian₂ Q.A Q.L).IsLB := DVR.linComb_isLB _ Q.isLB _ _
  have hl' : LamIs P'.A P'.L Q'.A (abelian₂ Q'.A Q'.L) e'.hom.left := by
    obtain ⟨φ₂, s₂, i₂⟩ := hχ.lamIs
    obtain ⟨φ₂', s₂', i₂'⟩ := LamIs.comp P'.isLB P.isLB lQ hψ.lamIs hl
    refine ⟨_, isSquare_tensor e'.hom, ?_⟩
    have k₁ := lbIso_pull_comp i₂ (e'.hom ⊗ₘ e'.hom).left
    rw [isSquare_unique (isSquare_comp (isSquare_tensor e'.hom) s₂) s₂' he'] at k₁
    exact LBIso.trans (DVR.linComb_isLB _ P'.isLB _ _) (pull_isLB lQ _)
      (pull_isLB (DVR.linComb_isLB _ Q'.isLB _ _) _) i₂' k₁.symm
  obtain ⟨t, ht, hi⟩ := GlobalTheory.T.exists_twoTorsion_translate_same_lambdaBundle hL Ω Q' P' e' hm hl'
  refine ⟨t.left ≫ χ, P'.A, ψ, (e'.hom ≫ ((toUnit Q'.A ≫ t) * 𝟙 Q'.A)).left ≫ χ, ?_, ?_, hψ.1.1, ?_, ?_⟩
  · rw [Category.assoc, hχ.1.1.w, ← Category.assoc, Over.w t]
    exact Category.id_comp _
  · rw [← PolBaseChange.eSec_comm hχ.1]
    exact ((sq_eq_one_iff t).1 ht).push hχ.1
  · rw [← he', ← Category.assoc]
    exact (isProd_transl e'.hom t).push hχ.1
  · exact LBIso.trans (pull_isLB P.isLB _) P'.isLB (pull_isLB Q.isLB _) hψ.2.2.symm
      (LBIso.trans P'.isLB (pull_isLB Q'.isLB _) (pull_isLB Q.isLB _) hi (lbIso_pull_comp hχ.2.2 _))
end GlobalTheory.KeyFam.SameLam
