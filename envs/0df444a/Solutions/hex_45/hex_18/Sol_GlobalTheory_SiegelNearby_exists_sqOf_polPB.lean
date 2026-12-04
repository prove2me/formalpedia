-- Prove2me | solution 1 for GlobalTheory.SiegelNearby.exists_sqOf_polPB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:07:46.771459+00:00
-- url     : https://prove2.me/submissions/6ef616fc-7d8d-4003-be62-6684243af041

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_ef.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricSqrtPrincipalSiegelFiniteEtaleStatement
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_52.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsTwoTorsionTranslateSameLambdaBundleStatement
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyComplexPointEqOfSamePeriodMatrixStatement
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLocalPeriodMatrix
import Definitions.hex_57.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSeparatingPairs
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_4e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNhdsSubsetImage
import Definitions.hex_45.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SqOfCalculus
import Definitions.hex_b7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHolomorphicChart
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SiegelFamilyNearbyPeriodsSameComponent
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_SiegelNearby_toUnit_left
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_SiegelNearby_exists_polPB
import Theorems.hex_ef.hex_65.Thm_GlobalTheory_SiegelNearby_transl_comm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_KeyFam_sqOf_calculus
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_b5.hex_7d.Thm_GlobalTheory_RigidTranslate_exists_rigid_translate
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_RigidTranslate_lbIso_diff_pull
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_14.hex_cd.Thm_GlobalTheory_T_exists_twoTorsion_translate_same_lambdaBundle
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_ZM_SiegPull_lbIso_pull_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_05.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_H1_transl_comm
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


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
open GlobalTheory GlobalTheory.SiegelNearby
open GlobalTheory.ZM.SiegPull GlobalTheory.RigidTranslate
variable {h k : ℕ} {o : Type} [CommRing o] {ζ : o} {S : Scheme.{0}} {s : S ⟶ Sp o}
namespace GlobalTheory.SiegelNearby
theorem _root_.solution (hL : Out.Laws) {R : Type} [CommRing R] {c : SiegPre h k ζ s} {f : Sp R ⟶ S}
    {Q : Out.PolAV (Sp R)} {φ : Q.A.left ⟶ c.A.left} (hQ : SqOf Q c f φ) (hT : TorsConst Q.A 2) (p : Sp ℂ ⟶ Sp R)
    {P₀ : Out.PolAV (Sp ℂ)} {φ₀ : P₀.A.left ⟶ c.A.left} (hP : SqOf P₀ c (p ≫ f) φ₀) :
    ∃ (Q' : Out.PolAV (Sp R)) (φ' : Q'.A.left ⟶ c.A.left) (ψ : P₀.A.left ⟶ Q'.A.left),
      SqOf Q' c f φ' ∧ PolPB P₀ Q' p ψ ∧ ψ ≫ φ' = φ₀ := by
  obtain ⟨Q₀, ψ₀, hpb⟩ := exists_polPB hL.polBaseChange Q p
  have h₀ := (sqOf_calculus h k o ζ S _ _ s c f).1 p Q Q₀ φ ψ₀ hQ hpb
  obtain ⟨e, he, heφ, hlam⟩ := (sqOf_calculus h k o ζ S _ S s c (p ≫ f)).2.1 Q₀ P₀ _ _ h₀ hP
  obtain ⟨t₀, ht₀, i₀⟩ := GlobalTheory.T.exists_twoTorsion_translate_same_lambdaBundle hL ℂ Q₀ P₀ e he hlam
  obtain ⟨t, ht, hy⟩ := hT ℂ ((𝟙_ (Over (Sp ℂ))).hom ≫ p) (pushHom hpb.1 _ t₀) (by rw [← map_pow, ht₀, map_one])
  have et : t₀.left ≫ ψ₀ = p ≫ t.left := by
    refine (congrArg (fun q => q.left) hy).trans ?_
    rw [Over.comp_left, toUnit_left]
    exact congrArg (· ≫ t.left) (Category.id_comp p)
  obtain ⟨Q', e', he', hg', hlam', i'⟩ := exists_rigid_translate hL R Q t ht
  have ee : e'.inv.left ≫ e'.hom.left = 𝟙 _ := by rw [← Over.comp_left, e'.inv_hom_id, Over.id_left]
  have : IsMonHom e'.symm.hom := inferInstanceAs (IsMonHom e'.inv)
  have gp : IsGrpPullback P₀.A Q'.A p (e.hom.left ≫ ψ₀ ≫ e'.inv.left) :=
    ((isGrpPullback_of_iso e).comp (hpb.1.comp (isGrpPullback_of_iso e'.symm))).congr
      ((Category.id_comp _).trans (Category.comp_id _)) rfl
  have hQ' := (sqOf_calculus h k o ζ S _ S s c f).2.2 Q Q' φ e' he' hg' hlam' hQ
  refine ⟨Q', e'.hom.left ≫ φ, e.hom.left ≫ ψ₀ ≫ e'.inv.left, hQ', ⟨gp, hP.2.1.trans hQ'.2.1.symm, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := exists_chart Q.isLB ((p ≫ t.left) (default : PrimeSpectrum ℂ))
    have j₁ := lbIso_diff_pull Q.isLB (e'.hom ≫ ((toUnit Q.A ≫ t) * 𝟙 Q.A)).left (toUnit Q'.A ≫ t).left
      (e.hom.left ≫ ψ₀ ≫ e'.inv.left) i fun z => by
        have : (e.hom.left ≫ ψ₀ ≫ e'.inv.left) ≫ (toUnit Q'.A ≫ t).left = P₀.A.hom ≫ p ≫ t.left := by
          rw [Over.comp_left, toUnit_left, ← Category.assoc, gp.1.w, Category.assoc]
        rw [this, Scheme.Hom.comp_apply, Subsingleton.elim (α := PrimeSpectrum ℂ) (P₀.A.hom z) default]
        exact hi
    have E : (e.hom.left ≫ ψ₀ ≫ e'.inv.left) ≫ (e'.hom ≫ ((toUnit Q.A ≫ t) * 𝟙 Q.A)).left =
        (e.hom ≫ ((toUnit Q₀.A ≫ t₀) * 𝟙 Q₀.A)).left ≫ ψ₀ := by
      rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, Category.assoc,
        transl_comm hpb.1 t t₀ et, ← Category.assoc e'.inv.left, ee, Category.id_comp]
    rw [E] at j₁
    have j₂ := LBIso.chartPull (Geo.Tor.chartPullPull _ _ (e.hom.left ≫ ψ₀ ≫ e'.inv.left) rfl)
      (Geo.Tor.chartPullPull _ _ _ rfl) i'
    have j₃ := LBIso.trans P₀.isLB (pull_isLB Q₀.isLB _) (pull_isLB Q.isLB _) i₀ (lbIso_pull_comp hpb.2.2 _)
    exact LBIso.trans P₀.isLB (pull_isLB Q.isLB _) (pull_isLB Q'.isLB _) j₃
      (LBIso.trans (pull_isLB Q'.isLB _) (pull_isLB (DVR.linComb_isLB _ Q.isLB _ _) _) (pull_isLB Q.isLB _) j₂ j₁).symm
  · rw [Category.assoc, Category.assoc, ← Category.assoc e'.inv.left, ee, Category.id_comp, heφ]
end GlobalTheory.SiegelNearby
