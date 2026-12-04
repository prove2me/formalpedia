-- Prove2me | solution 1 for GlobalTheory.ConstLin.hasCoords_iff_genRelR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:00:02.28444+00:00
-- url     : https://prove2.me/submissions/61664391-8b11-408a-a748-f667bf4ccbe1

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Theorems.hex_93.hex_23.Thm_P2M_GlobalTheory_ConstLin_comp_O__fccef906b04c
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6d.hex_0b.Thm_GlobalTheory_ConstFam_pmaps_val
import Theorems.hex_0d.hex_8f.Thm_GlobalTheory_ConstGrp_pmaps_of_genRelR
import Theorems.hex_82.hex_3e.Thm_GlobalTheory_ConstPoint_genRelR_of_val
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_d1.hex_09.Thm_GlobalTheory_DegPull_pmaps_val
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ce.hex_a2.Thm_GlobalTheory_FormalPoint_hasCoords_iff
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory GlobalTheory.ConstLin
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'} {D₀ : DegPre R}
  {I : Ideal R'} {D : DegData R' I} {A : PolAV (Spec (CommRingCat.of (FractionRing R')))}
  {G : Over (Spec (CommRingCat.of R'))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {Φ : D.toPre.P.A.left ⟶ D₀.P.A.left}
namespace GlobalTheory.ConstLin
theorem _root_.solution (gp : IsGrpPullback D.toPre.P.A D₀.P.A (spMap f) Φ)
    {w : LB.Iso D.toPre.P.L (D₀.P.L.pull Φ)} (hw : w.IsGen) (e : D₀.X ≃ D.toPre.X)
    {T : Over (Sp R)} {T' : Over (Sp R')} {h : T'.left ⟶ T.left} {g₀ : GtPt D₀ T} {g : GtPt D.toPre T'}
    (H : Thru w e.symm h g₀ g) (n : ℕ) {S : Type} [CommRing S] [IsLocalRing S] (r : Sp S ⟶ T'.left)
    (y : Sp S ⟶ (thickObj R' I n G).left) (hy : y ≫ (fstG I n G).left ≫ G.hom = r ≫ T'.hom) :
    FormalPoint.HasCoords U n g r y ↔
      ∀ x, GenRelR w (LB.pullGen _ _ _ ((U.gt n).t (e x)) y) (LB.pullGen _ _ _ (g₀.s x) (r ≫ h)) := by
  have hy' : y ≫ ((Over.map (thick R' I n)).obj (thickObj R' I n G)).hom = r ≫ T'.hom := by
    rw [← hy, Over.w (fstG I n G)]
  let y' : Over.mk (r ≫ T'.hom) ⟶ (Over.map (thick R' I n)).obj (thickObj R' I n G) := Over.homMk y hy'
  let r' : Over.mk (r ≫ T'.hom) ⟶ T' := Over.homMk r rfl
  have key : y ≫ (U.gt n).pG.left = r ≫ g.b.left → ∀ χ k,
      y ≫ D.toPre.Oφ (U.gt n).pG χ k = r ≫ DegPre.gtφT D.toPre T' g.b χ k := fun hb =>
    comp_Oφ y' r' _ _ (Over.OverMorphism.ext hb)
  have eP : y ≫ (U.gt n).pG.left = r ≫ g.b.left → ∀ χ (z : Sp S) J J',
      ∏ k, ConstFam.wVal w z J J' (𝟙 _ ≫ y ≫ D.toPre.Oφ (U.gt n).pG χ k) ^ Oinvε k =
        ∏ k, ConstFam.wVal w z J J' (r ≫ DegPre.gtφT D.toPre T' g.b χ k) ^ DegPre.gtε k := fun hb χ z J J' =>
    Finset.prod_congr rfl fun k _ => congrArg (fun q => ConstFam.wVal w z J J' q ^ DegPre.gtε k)
      ((Category.id_comp _).trans (key hb χ k))
  rw [FormalPoint.hasCoords_iff]
  constructor
  · rintro ⟨hb, hv⟩ x
    obtain ⟨χ, rfl⟩ := e.symm.surjective x
    rw [Equiv.apply_symm_apply]
    refine ConstPoint.genRelR_of_val hw D.toPre.P.isLB D₀.P.isLB (pullGen_isGen _ _ _ _ ((U.gt n).t_gen _) y)
      (pullGen_isGen _ _ _ _ (g₀.isGen _) _) (fun k => ?_) fun J J' hJ hJ' => ?_
    · rw [key hb, Category.assoc, (H χ).1 k, Category.assoc]
    · have a₀ := val_pull hJ (g₀.s (e.symm χ)) (r ≫ h) (𝟙 _)
      have a₁ := val_pull hJ' ((U.gt n).t χ) y (𝟙 _)
      rw [Category.id_comp] at a₀ a₁
      exact a₀.trans (((H χ).2 _ r _ J J' hJ hJ').trans
        (congrArg₂ (· * ·) (eP hb χ _ J J').symm (a₁.trans (hv χ _ J' hJ')).symm))
  · intro h'
    have h'' : ∀ χ, GenRelR w (LB.pullGen _ _ _ ((U.gt n).t χ) y)
        (LB.pullGen _ _ _ (g₀.s (e.symm χ)) (r ≫ h)) := fun χ => by
      have := h' (e.symm χ)
      rwa [Equiv.apply_symm_apply] at this
    have hb : y ≫ (U.gt n).pG.left = r ≫ g.b.left := gp.1.hom_ext
      (((h'' 0).1 2).trans ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) ((H 0).1 2).symm).trans
        (Category.assoc _ _ _).symm)))
      (by rw [Category.assoc, Category.assoc, Over.w, Over.w]; exact hy')
    refine ⟨hb, fun χ z J' hJ' => ?_⟩
    obtain ⟨J, hJ⟩ := ConstFam.exists_good' D₀.P.isLB z
    have P := ConstGrp.pmaps_of_genRelR ((isGen_iff w).1 hw) D.toPre.P.isLB D₀.P.isLB
      (pullGen_isGen _ _ _ _ ((U.gt n).t_gen _) y) (pullGen_isGen _ _ _ _ (g₀.isGen _) _) (h'' χ)
    have v := ConstFam.pmaps_val (fun k => ((h'' χ).1 k).trans (Category.id_comp _).symm) P (𝟙 _) hJ hJ'
    have a₀ := val_pull hJ (g₀.s (e.symm χ)) (r ≫ h) (𝟙 _ ≫ 𝟙 _)
    have a₁ := val_pull hJ' ((U.gt n).t χ) y (𝟙 _)
    rw [Category.id_comp y] at a₁
    have a₂ : (𝟙 _ ≫ 𝟙 _) ≫ r ≫ h = r ≫ h := by simp
    rw [a₂] at a₀
    exact mul_left_cancel ((congrArg₂ (· * ·) (eP hb χ _ J J') a₁).symm.trans
      (v.symm.trans (a₀.trans ((H χ).2 _ r _ J J' hJ hJ'))))
end GlobalTheory.ConstLin
