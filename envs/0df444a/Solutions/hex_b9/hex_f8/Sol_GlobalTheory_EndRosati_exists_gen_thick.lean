-- Prove2me | solution 1 for GlobalTheory.EndRosati.exists_gen_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:18:44.491136+00:00
-- url     : https://prove2.me/submissions/88f90a12-a39f-4e85-ad19-68e2be8ed446

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Theorems.hex_3c.hex_7d.Thm_GlobalTheory_EndRosati_exists_gen_invariant
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_82.hex_13.Thm_GlobalTheory_CoordCompare_exists_gen_of_val_eq
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_EndRosati_gen_iff_sum
import Theorems.hex_27.hex_c1.Thm_GlobalTheory_EndRosati_lift_push
import Theorems.hex_14.hex_11.Thm_GlobalTheory_EndRosati_push_fstG
import Theorems.hex_c3.hex_65.Thm_GlobalTheory_EndRosati_push_pG
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_62.hex_1e.Thm_GlobalTheory_TorusCoord_im_mul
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
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_93.hex_3a.Thm_P2M_GlobalTheory_EndRosati_ros_push__ed250746c023
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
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
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G)
variable (e : ℕ) {f g : G ⟶ G} [IsMonHom f] [IsMonHom g] {a b : D.toPre.P.A ⟶ D.toPre.P.A} [IsMonHom a] [IsMonHom b]
  (hf : (Over.pullback (thick R I e)).map f ≫ (U.gt e).q = (U.gt e).q ≫ (Over.pullback (thick R I e)).map a)
  (hg : (Over.pullback (thick R I e)).map g ≫ (U.gt e).q = (U.gt e).q ≫ (Over.pullback (thick R I e)).map b)
include hf hg
namespace GlobalTheory.EndRosati
theorem _root_.solution [ConnectedSpace (thickObj R I e G).left]
    (sj : Function.Surjective (G ⊗ G ⊗ G).hom.appTop.hom)
    (u : LB.Gen (LB.LinComb U.LG.L (rosatiφ G f g) rosatiε)) (hu : u.IsGen)
    (h₀ : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ u (zero2 G)) (LB.oneGen U.LG.L)) :
    ∃ t : LB.Gen (LB.LinComb D.toPre.P.L (fun k => pullback.fst (D.toPre.P.A ⊗ D.toPre.P.A).hom (thick R I e) ≫
      rosatiφ D.toPre.P.A a b k) rosatiε), t.IsGen := by
  obtain ⟨v, hv, hi⟩ := exists_gen_invariant U e hf hg sj u hu h₀
  have hM := D.toPre.P.isLB
  have := (U.gt e).q_affine
  let m := (U.gt e).q ⊗ₘ (U.gt e).q
  have : Flat m.left := MorphismProperty.pullbackMap (P := @Flat) (U.gt e).q_flat (U.gt e).q_flat
    (Over.w (U.gt e).q).symm (Over.w (U.gt e).q).symm
  have : Surjective m.left :=
    have : MorphismProperty.IsStableUnderComposition @Surjective.{0} := ⟨fun _ _ _ _ => inferInstance⟩
    MorphismProperty.pullbackMap (P := @Surjective) (U.gt e).q_surj (U.gt e).q_surj
      (Over.w (U.gt e).q).symm (Over.w (U.gt e).q).symm
  have qc : QuasiCompact (U.gt e).q.left := inferInstance
  have : QuasiCompact m.left := MorphismProperty.pullbackMap (P := @QuasiCompact) qc qc
    (Over.w (U.gt e).q).symm (Over.w (U.gt e).q).symm
  let Be := thickObj R I e D.toPre.P.A
  let π := lift (push (fstG I e D.toPre.P.A) (fst Be Be)) (push (fstG I e D.toPre.P.A) (snd Be Be))
  have hπ : m.left ≫ π.left = (lift (push (U.gt e).pG (fst _ _)) (push (U.gt e).pG (snd _ _))).left := by
    refine (lift_push (fstG I e D.toPre.P.A) (fst _ _ ≫ (U.gt e).q) (snd _ _ ≫ (U.gt e).q)).trans ?_
    simp only [push, Functor.map_comp, Category.assoc]
    rfl
  obtain ⟨v', hv', vv⟩ := exists_gen hM (φ' := fun k => m.left ≫ π.left ≫ rosatiφ D.toPre.P.A a b k) (ε' := rosatiε)
    (fun V _ h => Finset.prod_congr rfl fun k _ => congrArg (h · ^ rosatiε k)
      ((ros_push' (U.gt e).pG (TorusCoord.im_mul (U.gt e)) (push_pG U e hf) (push_pG U e hg) k).symm.trans
        ((congrArg (· ≫ _) hπ.symm).trans (Category.assoc _ _ _)))) v hv
  obtain ⟨t, ht, -⟩ := CoordCompare.exists_gen_of_val_eq hM _ _ m.left v' hv' fun Z r r' z J hJ h => by
    have hw : r ≫ (thickObj R I e G ⊗ thickObj R I e G).hom = r' ≫ (thickObj R I e G ⊗ thickObj R I e G).hom := by
      rw [← Over.w m, reassoc_of% h]
    let T := Over.mk (r' ≫ (thickObj R I e G ⊗ thickObj R I e G).hom)
    let s : T ⟶ thickObj R I e G ⊗ thickObj R I e G := Over.homMk r hw
    let s' : T ⟶ thickObj R I e G ⊗ thickObj R I e G := Over.homMk r' rfl
    have hs : s ≫ m = s' ≫ m := Over.OverMorphism.ext h
    have := hi T z J hJ (s ≫ fst _ _) (s' ≫ fst _ _) (s ≫ snd _ _) (s' ≫ snd _ _)
      (by simpa [m] using congrArg (· ≫ fst _ _) hs) (by simpa [m] using congrArg (· ≫ snd _ _) hs)
    rw [lift_comp_fst_snd, lift_comp_fst_snd] at this
    exact (vv _ r z J hJ).trans (this.trans (vv _ r' z J hJ).symm)
  have hn : (lift ((Over.pullback (thick R I e)).map (fst D.toPre.P.A D.toPre.P.A))
      ((Over.pullback (thick R I e)).map (snd D.toPre.P.A D.toPre.P.A))).left ≫ π.left =
      pullback.fst (D.toPre.P.A ⊗ D.toPre.P.A).hom (thick R I e) := by
    refine (lift_push (fstG I e D.toPre.P.A) _ _).trans ?_
    rw [push_fstG, push_fstG, lift_comp_fst_snd]
    rfl
  have := (gen_iff_sum hM _ _).1 ⟨_, DVR.pullGen_isGen _ _ _ _ ht (lift ((Over.pullback (thick R I e)).map
    (fst D.toPre.P.A D.toPre.P.A)) ((Over.pullback (thick R I e)).map (snd D.toPre.P.A D.toPre.P.A))).left⟩
  refine (gen_iff_sum hM _ _).2 (Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this)
  rw [← hn, Category.assoc]
end GlobalTheory.EndRosati
