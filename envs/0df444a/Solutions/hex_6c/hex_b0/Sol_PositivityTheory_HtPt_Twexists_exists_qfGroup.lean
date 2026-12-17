-- Prove2me | solution 1 for PositivityTheory.HtPt.Twexists.exists_qfGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:45:00.93078+00:00
-- url     : https://prove2.me/submissions/0fe09ab6-4e95-4cdd-9fea-71c825082e67

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_39.hex_5d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twexists
import Theorems.hex_78.hex_b6.Thm_P2M_PositivityTheory_HtPt_Twexists_kernel_props__e415be6e8b77
import Theorems.hex_6e.hex_3f.Thm_P2M_PositivityTheory_HtPt_Twexists_kernel_base_etale__71d5cb2111f1
import Theorems.hex_4b.hex_bf.Thm_PositivityTheory_HtPt_Twexists_lofp_pullback_map
import Theorems.hex_51.hex_43.Thm_PositivityTheory_HtPt_Twexists_exists_genPt
import Theorems.hex_aa.hex_4e.Thm_PositivityTheory_HtPt_Twexists_isUnit_natCast_frac
import Theorems.hex_fb.hex_a7.Thm_PositivityTheory_HtPt_Twexists_qfGroup_of_kernel
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_c2.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tors_exists_kernel_grp
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_GrpTangent_pullback_map_mulN
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_c3.hex_20.Thm_GlobalTheory_IsAffineQuotient_quasiCompact
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5c.hex_13.Thm_GlobalTheory_MulEtaleDvr_mulN_eq_pow
import Theorems.hex_e1.hex_3e.Thm_GlobalTheory_MulEtaleDvr_pullback_map_mulN
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Retract_quasiCompact
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_c7.hex_35.Thm_GlobalTheory_SemiAbMulFlat_flat_and_locallyQuasiFinite_pow
import Theorems.hex_94.hex_24.Thm_GlobalTheory_Serre_IsTensor_quasiCompact
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_SplitTorus_mulN_eq_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twexists
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tors ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
  {S : Scheme.{0}} {G : Over S} {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ}
namespace PositivityTheory.HtPt.Twexists
theorem _root_.solution [CharZero R] [IsAlgClosed (FractionRing R)] [IsLocallyNoetherian S] [GrpObj G]
    (hG : IsSemiAbelian G) (hN : N ≠ 0)
    (τ : T →* (Over.mk ((genPt R).hom ≫ x) ⟶ G)) (hinj : Function.Injective τ) (hτ : ∀ t, τ t ^ N = 1)
    (hsurj : ∀ g : Over.mk ((genPt R).hom ≫ x) ⟶ G, g ^ N = 1 → ∃ t, g = τ t) :
    ∃ (Γ : QFGroup R T) (i : Γ.G.left ⟶ G.left), Γ.IsTorsionAlong G x N i ∧ ∀ t, (Γ.pt t).left ≫ i = (τ t).left := by
  haveI : IsCommMonObj G := hG.comm
  haveI : Smooth G.hom := hG.smooth
  haveI : IsSeparated G.hom := hG.separated
  haveI : QuasiCompact G.hom := hG.quasiCompact
  have heq : (Over.pullback x).map ((𝟙 G) ^ N) = (𝟙 ((Over.pullback x).obj G)) ^ N := by
    rw [← GlobalTheory.MulEtaleDvr.mulN_eq_pow, GlobalTheory.MulEtaleDvr.pullback_map_mulN, GlobalTheory.MulEtaleDvr.mulN_eq_pow]
  have hpb0 := IsPullback.of_hasPullback ((𝟙 ((Over.pullback x).obj G)) ^ N) (η[(Over.pullback x).obj G])
  have hp : IsPullback (pullback.fst ((𝟙 ((Over.pullback x).obj G)) ^ N) (η[(Over.pullback x).obj G]))
      (toUnit _) ((𝟙 ((Over.pullback x).obj G)) ^ N) η[(Over.pullback x).obj G] := by
    convert hpb0 using 1
    exact toUnit_unique _ _
  obtain ⟨_, _, _⟩ := exists_kernel_grp hp
  have hfl := GlobalTheory.SemiAbMulFlat.flat_and_locallyQuasiFinite_pow S G hG N hN
  have hbc := GlobalTheory.AbLaw.MulN.isPullback_baseChange x ((𝟙 G) ^ N)
  haveI : Flat ((𝟙 ((Over.pullback x).obj G)) ^ N).left := by
    rw [← heq]
    exact MorphismProperty.of_isPullback (P := @Flat) hbc hfl.1
  haveI : LocallyQuasiFinite ((𝟙 ((Over.pullback x).obj G)) ^ N).left := by
    rw [← heq]
    exact MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) hbc hfl.2
  haveI : LocallyOfFinitePresentation ((𝟙 ((Over.pullback x).obj G)) ^ N).left := by
    rw [← heq]
    exact lofp_pullback_map x ((𝟙 G) ^ N)
  haveI : IsSeparated ((Over.pullback x).obj G).hom := by
    show IsSeparated (pullback.snd G.hom x)
    infer_instance
  haveI : QuasiCompact ((Over.pullback x).obj G).hom := by
    show QuasiCompact (pullback.snd G.hom x)
    infer_instance
  obtain ⟨hflat, hqf, hsep, hqc, hfp⟩ := kernel_props' hp
  haveI := hflat
  haveI := hqf
  haveI := hfp
  have hpt := fun g hg => exists_genPt (pullback ((𝟙 ((Over.pullback x).obj G)) ^ N) (η[(Over.pullback x).obj G])) g hg
  haveI := kernel_base_etale' (genPt R).hom hp (isUnit_natCast_frac hN)
  haveI : IsReduced (genPt R).left := by
    show IsReduced (Spec (CommRingCat.of (FractionRing R)))
    infer_instance
  have hred := GlobalTheory.isReduced_of_smooth_of_isReduced
    (pullback.snd (pullback ((𝟙 ((Over.pullback x).obj G)) ^ N) (η[(Over.pullback x).obj G])).hom (genPt R).hom)
  exact qfGroup_of_kernel hp hflat hqf hsep hqc hfp hred τ hinj hτ hpt hsurj
end PositivityTheory.HtPt.Twexists
