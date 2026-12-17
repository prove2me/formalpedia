-- Prove2me | solution 1 for GlobalTheory.ProdUnifExists.exists_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:49.55361+00:00
-- url     : https://prove2.me/submissions/d890ac0b-c698-4a25-abc7-56f46bc8cdf1

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrBoxOfIsSumDeg
import Definitions.hex_5e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExternalTensorRigidifiedCubicalProductStatement
import Definitions.hex_d0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibreProductSumPolarisedAbelianVariStatement
import Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionProductOverThickeningOfSumDataStatement
import Definitions.hex_36.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TMulOfBox
import Definitions.hex_16.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdUnit
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmCharHom
import Definitions.hex_cc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingBoxProductOfRestrictedIsosStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigAlongBox
import Definitions.hex_cb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastLast
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatBox
import Definitions.hex_40.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
import Definitions.hex_0a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegenerationStatement
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyLinearIndependentProductDegenerationStatement
import Definitions.hex_af.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionModIdealPowBoxProductEqBoxProductStatement
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDimTensor
import Definitions.hex_09.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamDimOfExpBij
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpBijOfBasisCard
import Definitions.hex_5f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationProductOfUniformisedGroups
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_PowTorusCoord_unit_box
import Theorems.hex_23.hex_ad.Thm_GlobalTheory_ProdUnifUnit_unit_box
import Theorems.hex_d7.hex_d1.Thm_GlobalTheory_ProdUnif_exists_boxGen
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_ProdUnif_pG_pr
import Theorems.hex_b1.hex_da.Thm_GlobalTheory_ProdUnif_tMul_of_box
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_12.hex_d2.Thm_GlobalTheory_T_torusExtension_product_over_thickening_of_sumData
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0b.hex_09.Thm_GlobalTheory_UnifPowAdm_IsComb_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_51.hex_96.Thm_P2M_GlobalTheory_ProdUnifWeight_weight_box__05e82b1fe863
import Theorems.hex_d5.hex_7e.Thm_P2M_GlobalTheory_ProdUnif_O__pr_6b48d4b2022d
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnifExists
open GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ D : DegData R I}
  {A₁ A₂ A : PolAV (Sp (FractionRing R))} {G₁ G₂ : Over (Sp R)}
  [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]
  {p₁ : D.toPre.P.A ⟶ D₁.toPre.P.A} {p₂ : D.toPre.P.A ⟶ D₂.toPre.P.A} {q₁ : D.toPre.X →+ D₁.toPre.X}
  {q₂ : D.toPre.X →+ D₂.toPre.X} {a₁ : A.A ⟶ A₁.A} {a₂ : A.A ⟶ A₂.A}
namespace GlobalTheory.ProdUnifExists
theorem _root_.solution (hD : IsSumDeg D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂)
    (w : LB.Iso D.toPre.P.L (extLB D₁.toPre.P.L D₂.toPre.P.L p₁.left p₂.left)) (hw : w.IsGen)
    (hc : IsBoxGen (φ := thφ D.toPre.P.A (x3 D.toPre.P.A)) (φ₁ := thφ D₁.toPre.P.A (x3 D₁.toPre.P.A))
      (φ₂ := thφ D₂.toPre.P.A (x3 D₂.toPre.P.A)) (ε := thε) w (p₁ ⊗ₘ p₁ ⊗ₘ p₁).left (p₂ ⊗ₘ p₂ ⊗ₘ p₂).left
      D.toPre.cub.t D₁.toPre.cub.t D₂.toPre.cub.t)
    (e : ℕ) (g₁ : GtCoord I D₁.toPre e G₁) (g₂ : GtCoord I D₂.toPre e G₂) :
    ∃ g : GtCoord I D.toPre e (G₁ ⊗ G₂),
      g.q ≫ (Over.pullback (thick R I e)).map p₁ = (Over.pullback (thick R I e)).map (fst G₁ G₂) ≫ g₁.q ∧
      g.q ≫ (Over.pullback (thick R I e)).map p₂ = (Over.pullback (thick R I e)).map (snd G₁ G₂) ≫ g₂.q ∧
      (∀ h : D₁.toPre.X → D.toPre.X, (∀ y, q₁ (h y) = y) → (∀ y, q₂ (h y) = 0) →
        ∃ τ : splitTorus (Sp (R ⧸ I ^ (e + 1))) D.toPre.X ⟶ splitTorus (Sp (R ⧸ I ^ (e + 1))) D₁.toPre.X,
          TorusHomOf h τ ∧ g.i ≫ (Over.pullback (thick R I e)).map (fst G₁ G₂) = τ ≫ g₁.i) ∧
      (∀ h : D₂.toPre.X → D.toPre.X, (∀ y, q₁ (h y) = 0) → (∀ y, q₂ (h y) = y) →
        ∃ τ : splitTorus (Sp (R ⧸ I ^ (e + 1))) D.toPre.X ⟶ splitTorus (Sp (R ⧸ I ^ (e + 1))) D₂.toPre.X,
          TorusHomOf h τ ∧ g.i ≫ (Over.pullback (thick R I e)).map (snd G₁ G₂) = τ ≫ g₂.i) ∧
      ∀ x, IsBoxGen (Y := (thickObj R I e (G₁ ⊗ G₂)).left) (Y₁ := (thickObj R I e G₁).left)
        (Y₂ := (thickObj R I e G₂).left) w ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left (g.t x) (g₁.t (q₁ x)) (g₂.t (q₂ x)) := by
  obtain ⟨q, i, q_hom, q_flat, q_surj, q_aff, i_hom, hker, hq₁, hq₂, hi₁, hi₂⟩ :=
    GlobalTheory.T.torusExtension_product_over_thickening_of_sumData R I e D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂ G₁ G₂ g₁ g₂ hD
  have := hD.hom₁
  have := hD.hom₂
  have hp₁ := pG_pr hq₁
  have hp₂ := pG_pr hq₂
  choose t ht H using fun x : D.toPre.X => exists_boxGen w hw D₁.toPre.P.isLB D₂.toPre.P.isLB D.toPre.P.isLB
    (Oφ_pr hD.c_pr₁ hp₁ x) (Oφ_pr hD.c_pr₂ hp₂ x) (g₁.t (q₁ x)) (g₁.t_gen _) (g₂.t (q₂ x)) (g₂.t_gen _)
  have e₂ : (Over.map (thick R I e)).map η[thickObj R I e (G₁ ⊗ G₂)] ≫
      ((Over.map (thick R I e)).map q ≫ D.toPre.prBe I e) = 1 := by
    rw [← Category.assoc, ← Functor.map_comp, IsMonHom.one_hom]
    refine Over.OverMorphism.ext ((cubeMapOf (isGrpPullback_pullback D.toPre.P.A (thick R I e))).e_comm.trans ?_)
    show thick R I e ≫ η[D.toPre.P.A].left = (𝟙 _ ≫ thick R I e) ≫ η[D.toPre.P.A].left
    rw [Category.id_comp]
  have aq : ((fst (splitTorus _ D.toPre.X) (thickObj R I e (G₁ ⊗ G₂)) ≫ i) * snd _ _) ≫ q = snd _ _ ≫ q := by
    rw [MonObj.mul_comp, Category.assoc, hker.w, ← Category.assoc, comp_toUnit, ← Hom.one_def, _root_.one_mul]
  have aO : (Over.map (thick R I e)).map (lift (fst (splitTorus _ D.toPre.X) (thickObj R I e (G₁ ⊗ G₂)) ≫ i)
        (snd _ _) ≫ μ[thickObj R I e (G₁ ⊗ G₂)]) ≫ ((Over.map (thick R I e)).map q ≫ D.toPre.prBe I e) =
      (Over.map (thick R I e)).map (snd (splitTorus _ D.toPre.X) (thickObj R I e (G₁ ⊗ G₂))) ≫
        ((Over.map (thick R I e)).map q ≫ D.toPre.prBe I e) := by
    rw [← Category.assoc, ← Functor.map_comp, ← Hom.mul_def, aq, Functor.map_comp, Category.assoc]
  choose j₁ hj₁ using fun y : D₁.toPre.X => hD.xsum.2 (y, 0)
  choose j₂ hj₂ using fun y : D₂.toPre.X => hD.xsum.2 (0, y)
  obtain ⟨τ₁, hτ₁, hκ₁⟩ := hi₁ j₁ (fun y => congrArg Prod.fst (hj₁ y)) (fun y => congrArg Prod.snd (hj₁ y))
  obtain ⟨τ₂, hτ₂, hκ₂⟩ := hi₂ j₂ (fun y => congrArg Prod.fst (hj₂ y)) (fun y => congrArg Prod.snd (hj₂ y))
  have hj : ∀ χ, j₁ (q₁ χ) + j₂ (q₂ χ) = χ := fun χ => hD.xsum.1 (by
    rw [map_add, hj₁, hj₂, Prod.mk_add_mk, add_zero, zero_add]; rfl)
  exact ⟨⟨q, q_hom, q_flat, q_surj, q_aff, i, i_hom, hker, t, ht,
    GlobalTheory.ProdUnif.tMul_of_box R _ _ _ p₁ p₂ q₁ q₂ hD w hc _ _ _ _ g₁.pG g₂.pG _ _ hp₁ hp₂ t g₁.t g₂.t H g₁.t_mul g₂.t_mul,
    fun χ => GlobalTheory.ProdUnifUnit.unit_box R _ _ _ p₁ p₂ q₁ q₂ w _ (thick R I e) _ _ _ _ _ _ g₁.pG g₂.pG χ (t χ) _ _ inferInstance
      inferInstance (H χ) e₂ (g₁.t_unit _) (g₂.t_unit _),
    fun χ => GlobalTheory.ProdUnifWeight.weight_box₂ R _ _ _ p₁ p₂ q₁ q₂ w _ (thick R I e) _ _ _ _ _ _ g₁.pG g₂.pG χ (t χ) _ _ inferInstance
      inferInstance (H χ) i g₁.i g₂.i j₁ j₂ τ₁ τ₂ (hj χ) hτ₁ hτ₂ hκ₁ hκ₂ aO (g₁.t_weight _) (g₂.t_weight _)⟩,
    hq₁, hq₂, hi₁, hi₂, H⟩
end GlobalTheory.ProdUnifExists
