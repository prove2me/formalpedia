-- Prove2me | solution 2 for GlobalTheory.ThetaTransport.quot_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:35:08.81574+00:00
-- url     : https://prove2.me/submissions/142fe35b-0ef3-4246-89a5-41c970c2d425

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Theorems.hex_0c.hex_be.Thm_GlobalTheory_ThetaTransport_exists_const
import Theorems.hex_dc.hex_8e.Thm_GlobalTheory_ThetaTransport_toFib_comp
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_ThetaTransport_ptMap_act
import Theorems.hex_a6.hex_8e.Thm_GlobalTheory_ThetaTransport_toFib_transl
import Theorems.hex_83.hex_ee.Thm_GlobalTheory_ThetaTransport_toFib_taut
import Theorems.hex_8c.hex_0b.Thm_GlobalTheory_ThetaTransport_res_taut
import Theorems.hex_bb.hex_d3.Thm_GlobalTheory_ThetaTransport_exists_toFib
import Theorems.hex_62.hex_1b.Thm_GlobalTheory_ThetaTransport_exists_primGen
import Theorems.hex_bf.hex_59.Thm_GlobalTheory_ThetaTransport_prod_prim
import Theorems.hex_96.hex_47.Thm_GlobalTheory_ThetaTransport_exists_quotGen
import Theorems.hex_58.hex_1f.Thm_GlobalTheory_ThetaTransport_surj_gx
import Theorems.hex_69.hex_8f.Thm_GlobalTheory_ThetaTransport_exists_transl_const
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_c3.hex_61.Thm_GlobalTheory_HeckeFrCompare_toFib_res
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_ThetaTrace_mem_transKer
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {Ω : Type} [CommRing Ω] {x x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} {Z : Scheme.{0}}
variable {x₁ x₂ : Sp Ω ⟶ Xo.X} {Ψ₁ : Gx x ⟶ Gx x₁} {Ψ₂ : Gx x ⟶ Gx x₂} {k : ℤ}
  {β₁ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₁ k)} {β₂ : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ₂ k)}
namespace GlobalTheory.ThetaTransport
theorem _root_.solution (l₁ : IsLinHom Ψ₁) (l₂ : IsLinHom Ψ₂) (h₁ : β₁.IsGen) (h₂ : β₂.IsGen)
    {c : Over.mk x ⟶ Xo.univ.t.G} (c₁ : c ∈ transKer _ Ψ₁) (c₂ : c ∈ transKer _ Ψ₂)
    (d₁ : c ≫ Xo.univ.t.act.act H.w0 ∈ transKer _ Ψ₁) (d₂ : c ≫ Xo.univ.t.act.act H.w0 ∈ transKer _ Ψ₂)
    (r : Z ⟶ Gx x) (z : Z) {J} (hJ : Good Xo.univ.t.PP.L z J) :
    val β₁ (r ≫ (translT Xo.univ.t.G c).left) z J * (val β₂ (r ≫ (translT Xo.univ.t.G c).left) z J)⁻¹ =
      val β₁ r z J * (val β₂ r z J)⁻¹ := by
  obtain ⟨g, hg, hv⟩ := exists_quotGen h₁ h₂
  obtain ⟨π, hπ⟩ := exists_primGen Xo.univ.t
  rw [← hv _ _ z J hJ, ← hv _ _ z J hJ]
  obtain ⟨σ, y, rfl⟩ := exists_toFib r
  have := Xo.univ.t.act.hom H.w0
  let w := Xo.univ.t.act.act H.w0
  let t₀ := (fst (Over.mk x) Xo.univ.t.G).left
  have F : ∀ (a : Over.mk (t₀ ≫ x) ⟶ Xo.univ.t.G) (V : Type) [CommGroup V] (h : (Gx x ⟶ Xo.univ.t.G.left) → V),
      ∏ i, h (toFib x t₀ a ≫ (![Ψ₂ ≫ (snd (Over.mk x₂) Xo.univ.t.G).left,
        Ψ₁ ≫ (snd (Over.mk x₁) Xo.univ.t.G).left] : Fin 2 → _) i) ^ (![1, -1] : Fin 2 → ℤ) i =
        h (ptMap l₂ t₀ a).left * (h (ptMap l₁ t₀ a).left)⁻¹ := fun a V _ h => by
    rw [Fin.prod_univ_two, ← zpow_neg_one, ← zpow_one (h (ptMap l₂ t₀ a).left)]; rfl
  let P := fun a : Over.mk (t₀ ≫ x) ⟶ Xo.univ.t.G => LB.pullGen _ _ _ g (toFib x t₀ a)
  have gP : ∀ a, (P a).IsGen := fun a => pullGen_isGen _ _ _ _ hg _
  obtain ⟨κ, hκ⟩ := exists_const Xo.univ.t.PP.isLB t₀ (surj_gx x) (fun V _ h => by
      refine (prod_sum₂ (K := (Fin 2 ⊕ Fin 2) ⊕ Fin 4) (K' := ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 4) (U := V) _
        (prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := Fin 4) (U := V) _
          (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (F _ V h) (F _ V h)) (prod_prim _ (ptMap l₁ t₀ (taut x)) h))
        (prod_neg _ _ (prod_sum₂ (K := (Fin 2 ⊕ Fin 2) ⊕ Fin 2) (K' := Fin 4) (U := V) _
          (prod_sum₂ (K := Fin 2 ⊕ Fin 2) (K' := Fin 2) (U := V) _
            (prod_sum₂ (K := Fin 2) (K' := Fin 2) (U := V) _ (F _ V h) (F _ V h)) (F _ V h))
          (prod_prim _ (ptMap l₂ t₀ (taut x)) h)))).trans ?_
      rw [map_mul, map_mul, map_one, map_one, ptMap_act, ptMap_act]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
      abel)
    (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _
        (gP (taut x * taut x ≫ w)) (gP 1)) (pullGen_isGen _ _ _ _ hπ (ptMap l₁ t₀ (taut x)).left))
      (invGen_isGen _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _
        (gP (taut x)) (gP (taut x))) (gP (taut x ≫ w))) (pullGen_isGen _ _ _ _ hπ (ptMap l₂ t₀ (taut x)).left))))
  let v := fun a : Over.mk (σ ≫ x) ⟶ Xo.univ.t.G => val g (toFib x σ a) z J
  have vP : ∀ a b, val (P b) (toFib x σ a) z J = v (HeckeFrCompare.res x (toFib x σ a) (toFib_fst x σ a) ≫ b) :=
    fun a b => (val_pull hJ _ _ _).trans (by rw [← toFib_res x _ (toFib_fst x σ a)])
  have tm : ∀ {x' : Sp Ω ⟶ Xo.X} {Ψ : Gx x ⟶ Gx x'} (l : IsLinHom Ψ) a,
      toFib x σ a ≫ (ptMap l t₀ (taut x)).left = toFib x σ a ≫ Ψ ≫ (snd (Over.mk x') Xo.univ.t.G).left :=
    fun l a => by rw [← toFib_comp, toFib_taut, Category.id_comp]
  have E₁ : ∀ a, (v (a * a ≫ w) * v 1 * val π (toFib x σ a ≫ Ψ₁ ≫ (snd (Over.mk x₁) Xo.univ.t.G).left) z J *
      (v a * v a * v (a ≫ w) * val π (toFib x σ a ≫ Ψ₂ ≫ (snd (Over.mk x₂) Xo.univ.t.G).left) z J)⁻¹).val =
      gs σ z ⊤ κ := fun a => by
    have := hκ _ (toFib x σ a) z J hJ
    rw [toFib_fst, val_mul hJ, val_inv, val_mul hJ, val_mul hJ, val_mul hJ, val_mul hJ, val_mul hJ, vP, vP, vP, vP,
      val_pull hJ, val_pull hJ, tm, tm, MonObj.comp_mul, MonObj.comp_one, ← Category.assoc, res_taut] at this
    exact this
  have E₂ : ∀ c' : Over.mk x ⟶ Xo.univ.t.G, c' ∈ transKer _ Ψ₁ → c' ∈ transKer _ Ψ₂ →
      ∃ u, ∀ a, v (toPt x σ ≫ c' * a) = u * v a := fun c' a₁ a₂ => by
    obtain ⟨b, hb⟩ := exists_transl_const hg (c := c') fun i => by
      fin_cases i
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) a₂)
      · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) a₁)
    have hb' : ∀ a, (v (toPt x σ ≫ c' * a) * (v a)⁻¹).val = gs σ z ⊤ b := fun a => by
      have := hb _ (toFib x σ a) z J hJ
      rwa [toFib_fst, toFib_transl] at this
    exact ⟨_, fun a => mul_inv_eq_iff_eq_mul.1 (Units.ext ((hb' a).trans (hb' 1).symm))⟩
  obtain ⟨u, hu⟩ := E₂ c c₁ c₂
  obtain ⟨u', hu'⟩ := E₂ _ d₁ d₂
  have E₃ := Units.ext ((E₁ (toPt x σ ≫ c * y)).trans (E₁ y).symm)
  rw [MonObj.mul_comp, Category.assoc, _root_.mul_mul_mul_comm, _root_.mul_assoc (toPt x σ ≫ c), hu, hu', hu, hu',
    ← toFib_transl, Category.assoc, Category.assoc, reassoc_of% (mem_transKer.1 c₁),
    reassoc_of% (mem_transKer.1 c₂)] at E₃
  have : u = 1 := by
    apply Additive.ofMul.injective
    have E₄ := congrArg Additive.ofMul E₃
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at E₄ ⊢
    linear_combination (norm := abel) -E₄
  rw [toFib_transl]
  exact (hu y).trans (by rw [this, _root_.one_mul])
end GlobalTheory.ThetaTransport
