-- Prove2me | solution 1 for GlobalTheory.GeneratorFrame.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:59.323379+00:00
-- url     : https://prove2.me/submissions/b1b028d0-1a7f-40df-aed9-c41a6f73db71

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_45.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsUnitOfGenerates
import Definitions.hex_23.hex_09.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFie
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_4a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaFrameExpansionFramedPointGenerator
import Theorems.hex_ae.hex_59.Thm_GlobalTheory_GeneratorFrame_gs_isoMaps
import Theorems.hex_d2.hex_d1.Thm_P2M_GlobalTheory_GeneratorFrame_gs_appLE__126f9094b09f
import Theorems.hex_6a.hex_92.Thm_GlobalTheory_GeneratorFrame_exists_spanning
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_GeneratorFrame_thFrame_of_spanning
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9e.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_of_sval
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.GeneratorFrame
namespace GlobalTheory.GeneratorFrame
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y) (P : PELUnif (maximalIdeal T.V) I.G) (ϖ : T.V), Irreducible ϖ → ∀ (F : Type) [Field F] [Algebra T.Fr F], letI := io.toAlgebra; letI : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra; ∀ (φ : T.Fr →ₐ[c.F] F), φ.toRingHom = algebraMap T.Fr F → ∀ (yF : FrPt Xo c F), FrMap φ y yF → ∀ (σ : P.U.toUnifPre.SecGF F 1) (θ : Fam P.D.toPre F 1), SecTieF I P F yF.x 1 σ yF.s → P.U.toUnifPre.ExpandsG F 1 σ θ → ThFrame P.D ϖ F θ := by
  intro E _ _ _ H Dw l Xo c T io y I P ϖ hϖ F _ _ φ hφ yF hy σ θ ht hθ
  let _ := io.toAlgebra
  let _ : Algebra c.F F := ((algebraMap T.Fr F).comp io).toAlgebra
  obtain ⟨hx, -, pm, hp₁, hp₂, hpm⟩ := hy
  rw [hφ] at hx hp₂
  obtain ⟨ϑ, hsp, hϑ⟩ := exists_spanning I.G.G.hom (congrArg RigLB.L P.bundle).symm I.θ
    (fun s => (I.θgen s).exists) I.m2.φ I.w2 I.σ I.θ2 I.maps2 I.pull
  refine thFrame_of_spanning GlobalTheory.firstFiveLaws.1 hϖ P.U ϑ hsp F σ
    (SectionScalarValuation.secScal_of_sval P.U.LG.isLB fun z J₂ hJ₂ => ?_) θ hθ
  let a : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Sp F :=
    (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left
  have w : UnifPre.gFK (R := T.V) (G := I.G.G) F ≫ I.G.G.hom =
      (a ≫ spMap (algebraMap T.Fr F)) ≫ spMap (algebraMap T.V T.Fr) := by
    have e₁ : (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G)).left ≫ pullback.snd I.G.G.hom (jK T.V) =
        a ≫ spMap (algebraMap T.Fr F) :=
      (Over.w (snd (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).trans
        (Over.w (fst (TFK (R := T.V) F) ((Over.pullback (jK T.V)).obj I.G.G))).symm
    rw [← e₁]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  obtain ⟨r, hr₁, hr₂⟩ : ∃ r : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ I.t'.G.left,
      r ≫ I.m2.φ = UnifPre.gFK (R := T.V) (G := I.G.G) F ∧ r ≫ I.t'.G.hom = a ≫ spMap (algebraMap T.Fr F) :=
    ⟨I.m2.cart.1.lift _ _ w, I.m2.cart.1.lift_fst _ _ w, I.m2.cart.1.lift_snd _ _ w⟩
  have w₁ : I.m1.φ ≫ Xo.univ.t.G.hom = I.t'.G.hom ≫ y.x := I.m1.cart.1.w
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : I.t'.G.left ⟶ Gx y.x, g ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = I.m1.φ ∧
      g ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = I.t'.G.hom :=
    ⟨pullback.lift (f := y.x) (g := Xo.univ.t.G.hom) _ _ w₁.symm, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have w₂ : a ≫ yF.x = (r ≫ I.m1.φ) ≫ Xo.univ.t.G.hom := by
    rw [Category.assoc, w₁, ← Category.assoc, hr₂, hx, Category.assoc]
  obtain ⟨zU, hz₁, hz₂⟩ : ∃ zU : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Gx yF.x,
      zU ≫ (snd (Over.mk yF.x) Xo.univ.t.G).left = r ≫ I.m1.φ ∧ zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left = a :=
    ⟨pullback.lift (f := yF.x) (g := Xo.univ.t.G.hom) _ _ w₂, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  have hz₃ : zU ≫ (fst (Over.mk yF.x) Xo.univ.t.G).left ≫ spMap (algebraMap T.Fr F) = r ≫ I.t'.G.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hz₂).trans hr₂.symm)
  have hc : zU ≫ pm = r ≫ g := by
    refine pullback.hom_ext (f := y.x) (g := Xo.univ.t.G.hom) ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₂).trans (hz₃.trans
        ((congrArg (r ≫ ·) hg₂).symm.trans (Category.assoc _ _ _).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (zU ≫ ·) hp₁).trans (hz₁.trans
        ((congrArg (r ≫ ·) hg₁).symm.trans (Category.assoc _ _ _).symm)))
  choose J₁ hJ₁ using fun χ : (UnifPre.GF (R := T.V) (G := I.G.G) F).left ⟶ Xo.univ.t.G.left =>
    exists_chart Xo.univ.t.PP.isLB (χ z)
  obtain ⟨j', hj'⟩ := exists_chart I.t'.PP.isLB (r z)
  have key := ht.2 _ r (𝟙 _) zU ((Category.id_comp _).trans hr₁.symm) hz₁ ((Category.id_comp _).trans hz₂.symm) hz₃
    z J₁ J₂ j' hJ₁ hJ₂ hj'
  have h₁ : r z ∈ (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) := mem_pull.2 (hJ₁ (r ≫ I.m1.φ))
  have le₁ : (Xo.univ.t.PP.L.pull I.m1.φ).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤
      g ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := fun x hx => Set.mem_iInter.2 fun _ => by
    have := mem_pull.1 hx
    rw [← hg₁] at this ⊢
    exact this
  have le₂ : (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) ≤ pm ⁻¹ᵁ (PPx y.x).U (fun _ => J₁ (r ≫ I.m1.φ)) :=
    fun x hx => Set.mem_iInter.2 fun _ => by
      have : (snd (Over.mk yF.x) Xo.univ.t.G).left x ∈ Xo.univ.t.PP.L.U (J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.1 hx 0
      rw [← hp₁] at this
      exact this
  have h₂ : zU z ∈ (PPx yF.x).U (fun _ => J₁ (r ≫ I.m1.φ)) := Set.mem_iInter.2 fun _ => by
    have := hJ₁ (r ≫ I.m1.φ)
    generalize J₁ (r ≫ I.m1.φ) = i at this ⊢
    rw [← hz₁] at this
    exact this
  have v₁ : sval yF.s zU z J₁ = (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j').val * gs r z _ (I.σ.f j') := by
    refine Eq.trans ?_ (gs_isoMaps I.maps1 r z _ j' h₁ hj')
    refine (sval_of yF.s zU z J₁ (fun _ => J₁ (r ≫ I.m1.φ)) (fun _ => congrArg J₁ hz₁)).trans ?_
    refine (congrArg (gs zU z _) (hpm _ le₂).symm).trans ((gs_appLE' zU pm z _ _ le₂ h₂ _).trans ?_)
    rw [hc]
    exact ((congrArg (gs r z _) (I.gen1 g hg₁ hg₂ _ le₁)).trans (gs_appLE' r g z _ _ le₁ h₁ _)).symm
  refine ((congrArg (fun q => sval ϑ q z J₂) ((Category.id_comp _).trans hr₁.symm)).trans
    (hϑ _ r z J₂ j' hJ₂ hj')).trans ?_
  rw [pow_one, pow_one] at key
  refine (Units.mul_left_inj (gv I.w1 r z (fun _ => J₁ (r ≫ I.m1.φ)) j')).1 (Eq.trans ?_ key.symm)
  refine Eq.trans ?_ (congrArg (· * _) v₁.symm)
  ring
end GlobalTheory.GeneratorFrame
