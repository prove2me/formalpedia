-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.triv_of_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:25.255797+00:00
-- url     : https://prove2.me/submissions/c0bbca64-65e7-4770-b5f3-5cd90de395fe

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfClosedFibre
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Theorems.hex_e5.hex_2e.Thm_GlobalTheory_UT_PullDescent_eq_top_of_thick
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d1.hex_20.Thm_GlobalTheory_AbTriv_exists_normalised
import Theorems.hex_b8.hex_cf.Thm_GlobalTheory_AbTriv_triv_of_pull_id
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_15.hex_46.Thm_GlobalTheory_SecAlg_existsUnique_sec
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_30.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen_of_isGen
import Theorems.hex_08.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen_of_isGen
import Theorems.hex_1e.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen_of_isGen
import Theorems.hex_b0.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_wchart_empty
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
open AbLaw AbTriv
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution (hG : GlobalFnsSt) {V : Type} [CommRing V] [IsDomain V] (I : Ideal V) [hV : IsAdicComplete I V]
    (B : Over (Spec (CommRingCat.of V))) [GrpObj B] (hB : IsAbelianScheme B) (hp : IsProjBy B.hom) (N : LB B.left)
    (hN : N.IsLB) (h₀ : Triv (N.pull (eSec B))) (ht : ∀ e, Triv (N.pull (fstG I e B).left)) : Triv N := by
  obtain ⟨c, hc⟩ := h₀
  have : UniversallyClosed B.hom := by have := hB.proper; infer_instance
  have hsm : Smooth B.hom := hB.smooth
  have he : eSec B ≫ B.hom = 𝟙 _ := by
    unfold eSec
    rw [Over.w]
    rfl
  have hpb : ∀ e, IsPullback (fstG I e B).left (thickObj V I e B).hom B.hom (thick V I e) := by
    intro e
    unfold fstG thickObj
    exact IsPullback.of_hasPullback B.hom (thick V I e)
  have hnorm : ∀ e, ∃ t : LB.Gen (N.pull (fstG I e B).left), t.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj V I e B).left)
      (b : Z ⟶ Spec (CommRingCat.of V)) (z : Z) (J), Good N z J → r ≫ (fstG I e B).left = b ≫ eSec B →
        val t r z J = val c b z J := fun e => GlobalTheory.AbTriv.exists_normalised hN he c hc (hpb e) (ht e)
  choose t htg htv using hnorm
  have hcompat : ∀ e z J, Good N z J → sval (Geo.Tor.genSec (t (e + 1)) (htg (e + 1))) (thickMap V I e B) z J =
      sval (Geo.Tor.genSec (t e) (htg e)) (𝟙 _) z J := by
    intro e z J hJ
    have hτ : thickMap V I e B ≫ (fstG I (e + 1) B).left = (fstG I e B).left := by
      clear * -
      unfold thickMap fstG
      simp only [Over.homMk_left, pullback.lift_fst, Category.comp_id]
    have hb := pullGen_isGen_of_isGen (L := N) (fun _ : PUnit => (fstG I (e + 1) B).left) (fun _ => 1) (t (e + 1)) (htg (e + 1))
      (thickMap V I e B)
    have hq := mulGen_isGen_of_isGen _ hb _ (invGen_isGen_of_isGen (L := N) (φ := fun _ : PUnit => (fstG I e B).left) (ε := fun _ => 1) (t e) (htg e))
    have hF : FormEq (Sum.elim (fun _ : PUnit => thickMap V I e B ≫ (fstG I (e + 1) B).left)
        (fun _ : PUnit => (fstG I e B).left)) (Sum.elim (fun _ => 1) fun _ => -1)
        (PEmpty.elim : PEmpty → ((thickObj V I e B).left ⟶ B.left)) PEmpty.elim := by
      intro U _ f
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, hτ, zpow_one, zpow_neg, Finset.univ_unique, Finset.prod_singleton,
        mul_inv_cancel, Finset.univ_eq_empty, Finset.prod_empty]
    obtain ⟨q, -, hqv⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_gen hN hF _ hq
    let j₀ : PEmpty → N.ι := PEmpty.elim
    have hratio : ∃ ρ : Γ((thickObj V I e B).left, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ (thickObj V I e B).left) (z : Z) (J),
        Good N z J → val (t (e + 1)) (r ≫ thickMap V I e B) z J = gm r z ⊤ ρ * val (t e) r z J := by
      refine ⟨res (ReciprocityTheory.ChartRestriction.G.DVR.wchart_empty (L := N) (Y := (thickObj V I e B).left) j₀).ge (q.s j₀),
        fun Z r z J hJ => ?_⟩
      have e₁ := hqv Z r z J hJ
      rw [val_mul hJ, val_inv, val_pull hJ] at e₁
      have e₂ : val q r z J = gm r z ⊤ (res (ReciprocityTheory.ChartRestriction.G.DVR.wchart_empty (L := N) (Y := (thickObj V I e B).left) j₀).ge (q.s j₀)) := by
        rw [val_of q r z J j₀ (fun k => k.elim)]
        exact (gm_res r z _ (by simp) _).symm
      rw [← e₂, e₁, inv_mul_cancel_right]
    obtain ⟨ρ, hρv⟩ := hratio
    have hρ : ρ = 1 := by
      have := hB.smooth
      have := hB.proper
      have hA : IsAbelianScheme (thickObj V I e B) := by
        have : IsCommMonObj B := hB.1
        refine ⟨inferInstance, ?_, ?_, ?_⟩
        · show Smooth (pullback.snd B.hom (thick V I e))
          infer_instance
        · show IsProper (pullback.snd B.hom (thick V I e))
          infer_instance
        · have : GeometricallyConnected B.hom := hB.4
          show GeometricallyConnected (pullback.snd B.hom (thick V I e))
          infer_instance
      obtain ⟨a, ha⟩ := (hG _ (thickObj V I e B) hA).2 ρ.val
      have hσc : (thick V I e ≫ eSec B) ≫ B.hom = 𝟙 _ ≫ thick V I e := by
        rw [Category.assoc, he]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      obtain ⟨σ, hσπ, hσp⟩ : ∃ σ : Spec (CommRingCat.of (V ⧸ I ^ (e + 1))) ⟶ (thickObj V I e B).left,
          σ ≫ (fstG I e B).left = thick V I e ≫ eSec B ∧ σ ≫ (thickObj V I e B).hom = 𝟙 _ :=
        ⟨pullback.lift _ _ hσc, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
      have hpt : ∀ w, gm σ w ⊤ ρ = 1 := by
        intro w
        obtain ⟨J', hJ'⟩ := GlobalTheory.UU.exists_good_pt hN w
        have h2 := hρv _ σ w J' hJ'
        rw [htv (e + 1) _ (σ ≫ thickMap V I e B) (thick V I e) w J' hJ' (by rw [Category.assoc, hτ, hσπ]),
          htv e _ σ (thick V I e) w J' hJ' hσπ] at h2
        exact mul_right_cancel (h2.symm.trans (_root_.one_mul _).symm)
      have hσρ : Units.map σ.appTop.hom.toMonoidHom ρ = 1 := by
        apply unit_ext
        intro x _
        rw [← GlobalTheory.UU.gm_top, hpt, map_one]
      have h4 : (σ ≫ (thickObj V I e B).hom).appTop.hom a = σ.appTop.hom ρ.val := by
        rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, ha]
      rw [hσp, Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] at h4
      have h5 : σ.appTop.hom ρ.val = 1 := congrArg Units.val hσρ
      ext1
      rw [← ha, h4, h5, map_one, Units.val_one]
    have h1 := hρv _ (𝟙 _) z J hJ
    rw [hρ, map_one, _root_.one_mul, Category.id_comp] at h1
    rw [sval_genSec _ _ _ _ hJ, sval_genSec _ _ _ _ hJ, h1]
    all_goals rfl
  obtain ⟨s, hs, -⟩ := GlobalTheory.SecAlg.existsUnique_sec V I hV B hsm hp N hN (fun e => Geo.Tor.genSec (t e) (htg e)) hcompat
  have hmem : ∀ z, (fstG I 0 B).left z ∈ nonzeroLocus s := by
    intro z
    obtain ⟨J, hJ⟩ := GlobalTheory.UU.exists_good_pt hN z
    have e1 := hs 0 z J hJ
    rw [sval_genSec _ _ _ _ hJ] at e1
    have hW := hJ.mem (fun _ : PUnit => 𝟙 B.left) (fstG I 0 B).left
    unfold sval at e1
    beta_reduce at e1
    replace e1 := (gs_eq _ z _ hW _).symm.trans e1
    have hu := e1.symm ▸ Units.isUnit (val (t 0) (𝟙 _) z J)
    have hz := (Scheme.mem_basicOpen _ _ z hW).2 hu
    have hz' : z ∈ (fstG I 0 B).left ⁻¹ᵁ B.left.basicOpen (s.f (fun _ => J ((fstG I 0 B).left ≫ 𝟙 B.left))) := by
      rw [AlgebraicGeometry.Scheme.preimage_basicOpen]
      exact hz
    unfold nonzeroLocus
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨_, hz'⟩
  have htop : nonzeroLocus s = ⊤ := eq_top_of_thick I B (nonzeroLocus s) hmem
  have hgen : Triv (N.pull (𝟙 B.left)) := by
    clear * - htop
    have hU : ∀ j, IsUnit (s.f j) := by
      intro j
      refine B.left.toRingedSpace.isUnit_of_isUnit_germ _ (s.f j) fun x hx => ?_
      have hx' : x ∈ nonzeroLocus s := htop ▸ trivial
      unfold nonzeroLocus at hx'
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx'
      have hxk : x ∈ (N.pull (𝟙 B.left)).U k := B.left.basicOpen_le _ hk
      have hxjk : x ∈ (N.pull (𝟙 B.left)).U j ⊓ (N.pull (𝟙 B.left)).U k := ⟨hx, hxk⟩
      have e1 := congrArg (B.left.presheaf.germ _ x hxjk).hom (s.compat j k)
      simp only [map_mul, TopCat.Presheaf.germ_res_apply] at e1
      have h3 : IsUnit (B.left.presheaf.germ _ x hx (s.f j)) := by
        rw [e1]
        exact ((N.pull (𝟙 B.left)).g j k).isUnit.map _ |>.mul ((B.left.mem_basicOpen (s.f k) x hxk).1 hk)
      exact h3
    refine ⟨⟨fun j => (hU j).unit⟩, fun i j => ?_⟩
    ext1
    simp only [res, Units.coe_map, Units.val_mul, IsUnit.unit_spec]
    exact s.compat i j
  exact GlobalTheory.AbTriv.triv_of_pull_id hgen
end GlobalTheory.UT.PullDescent
