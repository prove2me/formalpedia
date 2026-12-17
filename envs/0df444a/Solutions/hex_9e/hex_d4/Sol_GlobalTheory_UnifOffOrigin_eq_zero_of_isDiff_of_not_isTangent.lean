-- Prove2me | solution 1 for GlobalTheory.UnifOffOrigin.eq_zero_of_isDiff_of_not_isTangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:33:35.024559+00:00
-- url     : https://prove2.me/submissions/13f23128-5642-493d-afc6-1076687dd66c

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_de.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservingMapGivesEndomorphism
import Definitions.hex_fc.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertLineBundle
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_d9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialZeroOfNotTangent
import Theorems.hex_72.hex_6d.Thm_GlobalTheory_UnifOffOrigin_exists_affine_mem_mem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_67.hex_63.Thm_GlobalTheory_ArchMetricCompare_eq_zero_of_isDiff
import Theorems.hex_7a.hex_f1.Thm_GlobalTheory_ArchMetricCompare_isDiff_zero
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_ArchMetricCompare_isTangent_zero
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_77.hex_35.Thm_GlobalTheory_EllipticKey_ex_zero_left
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_FixedPoint_top_le_preimage_iff_mem
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_RealMult_Obj_IsPullBy_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ed.hex_5f.Thm_GlobalTheory_TangentOrigin_ex_zero_left
import Theorems.hex_13.hex_cd.Thm_GlobalTheory_TangentOrigin_ext_evalPt
import Theorems.hex_67.hex_89.Thm_GlobalTheory_TangentOrigin_isDiff_iff
import Theorems.hex_0e.hex_2a.Thm_GlobalTheory_TangentOrigin_jet_fst
import Theorems.hex_a7.hex_ae.Thm_GlobalTheory_TangentOrigin_tangent_fst
import Theorems.hex_80.hex_39.Thm_GlobalTheory_TangentOrigin_tangent_mem_iff
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_dd.hex_1a.Thm_GlobalTheory_TorusAlg_isDiff_zero
import Theorems.hex_44.hex_87.Thm_GlobalTheory_TorusAlg_isTangent_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6e.hex_65.Thm_GlobalTheory_UnifCompare_isDiff_iff
import Theorems.hex_e0.hex_82.Thm_GlobalTheory_UnifLieBasis_isDiff_zero
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.UnifOffOrigin
namespace GlobalTheory.UnifOffOrigin
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (𝔠 : FracId F)
    (X : Obj F 𝔠 (Sp ℂ)) (L : LB X.A.left) (n : ℕ)
    (u : HolUnif X.A L n) (w : Fin n → ℂ) (v : epsR ℂ ⟶ X.A), u.IsDiff w v → ¬ IsTangent v → w = 0 := by
  intro F _ _ 𝔠 X L n u w v hd hv
  let pt : PrimeSpectrum ℂ := default
  obtain ⟨W, hW, hx, h0⟩ := exists_affine_mem_mem X ((spMap TangentOrigin.fstC ≫ v.left) pt) ((u.ex 0).left pt)
  have hx' : ⊤ ≤ (spMap TangentOrigin.fstC ≫ v.left) ⁻¹ᵁ W := (top_le_preimage_iff_mem _ _).2 hx
  have h0' : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ W := (top_le_preimage_iff_mem _ _).2 h0
  have hv' : ⊤ ≤ v.left ⁻¹ᵁ W := (TangentOrigin.top_le_preimage_iff v.left W).2 hx'
  have hsnd : ∀ f, (TangentOrigin.evalPt (R := DualNumber ℂ) v.left W hv' f).snd =
      (TangentOrigin.jet u w W h0' f).snd := fun f => hd W hv' f
  have hfst : ∀ f, (TangentOrigin.evalPt (R := DualNumber ℂ) v.left W hv' f).fst =
      TangentOrigin.evalPt (spMap TangentOrigin.fstC ≫ v.left) W hx' f := fun f =>
    (TangentOrigin.evalPt_spMap_comp _ v.left W hv' hx' f).symm
  have key : ∀ f, (TangentOrigin.evalPt (spMap TangentOrigin.fstC ≫ v.left) W hx' f -
      TangentOrigin.evalPt (u.ex 0).left W h0' f) * (TangentOrigin.jet u w W h0' f).snd = 0 := by
    intro f
    have e := hsnd (f * f)
    rw [map_mul, map_mul, DualNumber.snd_mul, DualNumber.snd_mul, hsnd f, hfst f,
      TangentOrigin.jet_fst] at e
    linear_combination e / 2
  obtain ⟨h, hh⟩ : ∃ h, TangentOrigin.evalPt (spMap TangentOrigin.fstC ≫ v.left) W hx' h ≠
      TangentOrigin.evalPt (u.ex 0).left W h0' h := by
    by_contra hc
    push_neg at hc
    exact hv ((TangentOrigin.ext_evalPt hW hx' h0' (RingHom.ext hc)).trans (TangentOrigin.ex_zero_left u))
  have hdh : (TangentOrigin.jet u w W h0' h).snd = 0 := (mul_eq_zero.1 (key h)).resolve_left (sub_ne_zero.2 hh)
  have hδ : ∀ f, (TangentOrigin.jet u w W h0' f).snd = 0 := by
    intro f
    by_cases hf : TangentOrigin.evalPt (spMap TangentOrigin.fstC ≫ v.left) W hx' f =
        TangentOrigin.evalPt (u.ex 0).left W h0' f
    · have k2 := key (f + h)
      rw [map_add, map_add, hf, add_sub_add_left_eq_sub] at k2
      have e := (mul_eq_zero.1 k2).resolve_left (sub_ne_zero.2 hh)
      rwa [map_add, TrivSqZeroExt.snd_add, hdh, add_zero] at e
    · exact (mul_eq_zero.1 (key f)).resolve_left (sub_ne_zero.2 hf)
  have ht := ArchMetricCompare.isTangent_zero X.A
  have h₁ := (TangentOrigin.tangent_mem_iff (u := u) ht W).2 h0'
  refine ArchMetricCompare.eq_zero_of_isDiff u ((TangentOrigin.isDiff_iff ht hW h₁ h0' w).2
    (RingHom.ext fun f => TrivSqZeroExt.ext (TangentOrigin.tangent_fst ht h₁ h0' f) ?_))
  have e := ArchMetricCompare.isDiff_zero u W h₁ f
  rw [map_zero] at e
  exact e.trans (hδ f).symm
end GlobalTheory.UnifOffOrigin
