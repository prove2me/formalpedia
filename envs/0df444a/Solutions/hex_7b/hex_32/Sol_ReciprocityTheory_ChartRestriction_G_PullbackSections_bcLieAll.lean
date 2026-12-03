-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.bcLieAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:46:19.895859+00:00
-- url     : https://prove2.me/submissions/27752280-3b2e-412a-8567-530aac4f3dc0

import Definitions.hex_ad.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBridgeC
import Definitions.hex_d4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeH
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_0b.Thm_Formalism_L2_Pj_dualMap_comp_alg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_db.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Chart_frameLieBCR
import Theorems.hex_e8.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isGrpPullback_factor
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_eig_basis_of_full
import Theorems.hex_f6.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isLieComb_iff
import Theorems.hex_8a.hex_fe.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isTangent_iff
import Theorems.hex_10.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_push_inj
import Theorems.hex_d7.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_push_scK
import Theorems.hex_98.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_push_surj
import Theorems.hex_cf.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_push_uS
import Theorems.hex_e8.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_tv_sum
import Theorems.hex_89.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_uS_basis
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (c : Coeff l) {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (ψ : S →ₐ[c.F] T)
    (y : FrPt Xo c S) (τ : E →+* ℂ) (w : Sp (DualNumber T) ⟶ Xo.univ.t.G.left)
    (hw : IsTanAt (spMap ψ.toRingHom ≫ y.x) w) (he : IsEigAt c τ w) : ∃! a : Fin (Dw.mult τ) → T,
      IsCombAt (spMap ψ.toRingHom ≫ y.x) (fun i => spMap (dualMap ψ.toRingHom) ≫ y.u τ i) a w := by
  let x := spMap ψ.toRingHom ≫ y.x
  have tn : ∀ τ i, IsTanAt x (spMap (dualMap ψ.toRingHom) ≫ y.u τ i) := fun τ i => tan_bc ψ.toRingHom (y.tan τ i)
  refine eig_basis_of_full (fun τ i => spMap (dualMap ψ.toRingHom) ≫ y.u τ i) tn (fun τ i => eig_bc ψ τ (y.eig τ i))
    (fun m => ?_) τ w hw he
  have h := hS (Xo := Xo) x
  choose u' hu' using fun i => push_surj h (tv (tvOf (tn (eB Dw i).1 (eB Dw i).2)))
  have := Xo.univ.t.semi.smooth
  have : Smooth ((Over.pullback y.x).obj Xo.univ.t.G).hom := show Smooth (pullback.snd _ _) from inferInstance
  have gp := Chart.isGrpPullback_factor y.x (spMap ψ.toRingHom) h
  have bs : IsLieBasis u' := Chart.frameLieBCR _ (uS_basis y) ψ.toRingHom gp (fun a b v hv => push_inj h (by
      have := smT_add x _ ((isTangent_iff h v).1 ((Chart.isTan_iff _).1 hv)) a b
      rw [← push_scK h, ← push_scK h, ← push_scK h, ← map_mul] at this
      exact this)) (fun i => (isTangent_iff h _).2 (by rw [hu']; exact tv_mem _)) fun i => by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      exact (congrArg (fun q => q.left) (hu' i)).trans (congrArg (_ ≫ ·) (congrArg (fun q => q.left) (push_uS y i)).symm)
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, Over.w (u' i), Category.assoc]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (Over.w (uS y i)).symm)
      exact (spMap_comp_spMap _ _).trans ((congrArg spMap (dualMap_comp_alg _).symm).trans (spMap_comp_spMap _ _).symm)
  obtain ⟨p, hp⟩ := push_surj h (tv m)
  have key : ∀ a, IsLieComb a u' p ↔ m = ∑ k, a ((eB Dw).symm k) • tvOf (tn k.1 k.2) := fun a => by
    rw [isLieComb_iff h, hp, ← (eB Dw).sum_comp]
    simp only [Equiv.symm_apply_apply, hu']
    exact ⟨fun q => tanM_ext (q.trans (by rw [tv_sum]; rfl)), fun q => (congrArg tv q).trans (by rw [tv_sum]; rfl)⟩
  obtain ⟨a, ha, hu⟩ := bs.2 p ((isTangent_iff h p).2 (by rw [hp]; exact tv_mem m))
  refine ⟨fun k => a ((eB Dw).symm k), (key a).1 ha, fun b hb => ?_⟩
  have := hu (fun i => b (eB Dw i)) ((key _).2 (by simpa using hb))
  funext k; rw [← this]; simp
end ReciprocityTheory.ChartRestriction.G.PullbackSections
