-- Prove2me | solution 1 for GlobalTheory.SmallTrait.exists_small_base_trait
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:54:45.559901+00:00
-- url     : https://prove2.me/submissions/c5367757-2687-4d84-b4dd-312119592140

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_43.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtensionStatement
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_2c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingOfMinimal
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapClosedPointOfSurjective
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_2f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformization
import Theorems.hex_3a.hex_af.Thm_GlobalTheory_SmallTrait_spMap_field_point
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_7e.hex_76.Thm_GlobalTheory_AbelianLocusNormalisation_isProper_of_isProjOver
import Theorems.hex_7a.hex_f8.Thm_GlobalTheory_AbelianSubgroupFinite_exists_lift_of_range_subset
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ba.Thm_GlobalTheory_ArcIntegral_range_j_subset
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e9.hex_15.Thm_GlobalTheory_BdDim_IsAbPart_trans
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f6.hex_0d.Thm_GlobalTheory_HomExt_exists_lift_of_range_subset
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_55.hex_80.Thm_GlobalTheory_ModelRelCompare_densePart
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_QuotModel_densePart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_ad.hex_b0.Thm_GlobalTheory_SchemeWords_isProper_of_isProjOver
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_82.hex_61.Thm_GlobalTheory_SpecialStalk_countable_stalk
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_b4.hex_da.Thm_GlobalTheory_T_exists_countable_complete_dvr_extension
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_b0.hex_06.Thm_GlobalTheory_ThetaDescent_isProper_of_isProjOver
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_TopOfFamily_range_j_subset
import Theorems.hex_aa.hex_6e.Thm_GlobalTheory_TorRef_exists_base_trait
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_65.hex_d8.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.BdDim GlobalTheory.Models GlobalTheory.LN GlobalTheory.Toroidal GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SmallTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.SmallTrait
theorem _root_.solution (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (x : Y.X) (hx : x ∉ abLocus Y.t.G) :
    ∃ (T : CDVR) (χ : Sp T.V ⟶ Y.X) (y : Sp (FractionRing T.V) ⟶ Xo.XF c), Cardinal.mk T.V ≤ Cardinal.continuum ∧
      χ (closedPoint T.V : Sp T.V) = x ∧ y ≫ Y.j = jK T.V ≫ χ := by
  haveI := c.fin
  haveI : NumberField c.F := {}
  obtain ⟨hβ, -, -⟩ := GlobalTheory.CoeffRings.coeff_isDedFrac E H l c
  haveI := GlobalTheory.ThetaDescent.isProper_of_isProjOver Y.proj
  obtain ⟨-, -, -, _, _, -, -⟩ := GlobalTheory.ModelRelCompare.densePart Y hβ
  obtain ⟨T, χ, y, rfl, hy⟩ := exists_base_trait Y hβ x
  haveI : Countable (𝓞 c.F) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  let x : Y.X := χ (closedPoint T.V : Sp T.V)
  let A : Type := Y.X.presheaf.stalk x
  have hA : Countable A := GlobalTheory.SpecialStalk.countable_stalk Y.s x
  let φ : A →+* T.V := (Scheme.stalkClosedPointTo (R := .of T.V) χ).hom
  have hφl : IsLocalHom φ := inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo (R := .of T.V) χ).hom)
  let f : Sp A ⟶ Y.X := Y.X.fromSpecStalk x
  have hfac : spMap φ ≫ f = χ := Scheme.Spec_stalkClosedPointTo_fromSpecStalk (R := .of T.V) χ
  have hfc : f (closedPoint A : Sp A) = x := Scheme.fromSpecStalk_closedPoint
  let q : Sp (FractionRing T.V) := (⊥ : PrimeSpectrum (FractionRing T.V))
  have hq := spMap_field_point φ (algebraMap T.V (FractionRing T.V)) (IsFractionRing.injective _ _) q
  have hgen : f ((spMap (algebraMap T.V (FractionRing T.V)) ≫ spMap φ) q) ∈ Set.range Y.j := by
    refine ⟨y q, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hy, Category.assoc, hfac]
  have hne : ∃ a ∈ maximalIdeal A, φ a ≠ 0 := by
    by_contra hn
    push Not at hn
    have e : (spMap (algebraMap T.V (FractionRing T.V)) ≫ spMap φ) q = (closedPoint A : Sp A) := by
      apply PrimeSpectrum.ext
      refine ((maximalIdeal.isMaximal A).eq_of_le
        ((spMap (algebraMap T.V (FractionRing T.V)) ≫ spMap φ) q).isPrime.ne_top ?_).symm
      rw [hq]
      exact hn
    rw [e, hfc] at hgen
    exact hx (GlobalTheory.ArcIntegral.range_j_subset Y hgen)
  obtain ⟨T', ψ, hψ, hker, hcard⟩ := GlobalTheory.T.exists_countable_complete_dvr_extension A T.V φ hA hφl hne
  obtain ⟨y', hy'⟩ := GlobalTheory.HomExt.exists_lift_of_range_subset Y.j
    (spMap (algebraMap T'.V (FractionRing T'.V)) ≫ spMap ψ ≫ f) (by
      rintro _ ⟨p, rfl⟩
      have e : (spMap (algebraMap T'.V (FractionRing T'.V)) ≫ spMap ψ) p =
          (spMap (algebraMap T.V (FractionRing T.V)) ≫ spMap φ) q :=
        PrimeSpectrum.ext (((spMap_field_point ψ _ (IsFractionRing.injective _ _) p).trans hker).trans hq.symm)
      rw [← Category.assoc, Scheme.Hom.comp_apply, e]
      exact hgen)
  refine ⟨T', spMap ψ ≫ f, y', hcard, ?_, hy'⟩
  exact (Scheme.Hom.comp_apply (spMap ψ) f _).trans ((congrArg f (comap_closedPoint ψ)).trans hfc)
end GlobalTheory.SmallTrait
