-- Prove2me | solution 1 for GlobalTheory.ArcQBC.gtTanR_of_letBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:43.166098+00:00
-- url     : https://prove2.me/submissions/d453e672-5458-4b27-bf5f-69b02c4c050b

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Theorems.hex_18.hex_ca.Thm_GlobalTheory_ArcQBC_letBC_iff
import Theorems.hex_81.hex_a6.Thm_GlobalTheory_ArcQBC_dual_fst
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_6d.hex_0b.Thm_GlobalTheory_ConstFam_pmaps_val
import Theorems.hex_e5.hex_a1.Thm_GlobalTheory_ConstPoint_exists_gtPt_through
import Theorems.hex_d1.hex_09.Thm_GlobalTheory_DegPull_pmaps_val
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory GlobalTheory.ArcQBC
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {f : A →+* A'} {D₀ : DegPre A}
  {D₁ : DegPre A'} (p : IsPullDeg f D₀ D₁)
namespace GlobalTheory.ArcQBC
theorem _root_.solution (hG : GlobalFnsSt) {ν : GtPt D₀ (epsR A)} {ν' : GtPt D₁ (epsR A')} (h : LetBC p ν ν')
    (ht : GtTanR ν) : GtTanR ν' := by
  have gp := pull_grp p
  rw [letBC_iff] at h
  obtain ⟨g₀, ⟨z₁, z₂⟩, q₁, q₂⟩ := ht
  obtain ⟨g, hg⟩ := ConstPoint.exists_gtPt_through hG gp p.w_gen p.xe.toAddMonoidHom p.c_pr
    (T := Over.mk (𝟙 (Sp A))) (T' := Over.mk (𝟙 (Sp A'))) (spMap f)
    ((Category.comp_id _).trans (Category.id_comp _).symm) g₀
  let ρ : Over.mk (𝟙 (Sp A')) ⟶ epsR A' := Over.homMk (spMap (TrivSqZeroExt.fstHom A' A' A').toRingHom) (by
    refine (spMap_comp _ _).symm.trans (Eq.trans (congrArg spMap ?_) (Spec.map_id _))
    exact RingHom.ext fun x => by simp [TrivSqZeroExt.algebraMap_eq_inl])
  have hb : g.b.left ≫ prj p = spMap f ≫ g₀.b.left := (hg 0).1 2
  have b₀ : g.b = 1 := Over.OverMorphism.ext (gp.1.hom_ext (hb.trans (by
    rw [z₁]; exact ((hg 0).1 3).symm)) ((Over.w _).trans (Over.w _).symm))
  have b₁ : g.b = ρ ≫ ν'.b := Over.OverMorphism.ext (gp.1.hom_ext (hb.trans (by
    rw [q₁, ← Category.assoc, ← dual_fst, Category.assoc, ← h.1]
    exact (Category.assoc _ _ _).symm)) ((Over.w _).trans (Over.w _).symm))
  have v : ∀ χ (y : (Over.mk (𝟙 (Sp A'))).left) J J', Good D₀.P.L y J → Good D₁.P.L y J' → val (g₀.s (p.xe χ)) (𝟙 _ ≫ spMap f) y J =
      (ConstFam.wVal p.w y J J' (cP D₁ (Over.mk (𝟙 (Sp A'))) χ * (𝟙 _ ≫ g.b)).left)⁻¹ *
        ConstFam.wVal p.w y J J' (cP D₁ (Over.mk (𝟙 (Sp A'))) χ).left * ConstFam.wVal p.w y J J' (𝟙 _ ≫ g.b).left *
        (ConstFam.wVal p.w y J J' (1 : Over.mk (𝟙 (Sp A')) ⟶ D₁.P.A).left)⁻¹ * val (g.s χ) (𝟙 _) y J' :=
    fun χ y J J' hJ hJ' => ((hg χ).2 _ (𝟙 _) y J J' hJ hJ').trans (congrArg (· * _)
      (FormalPoint.prod_gtφT (𝟙 (Over.mk (𝟙 (Sp A')))) g.b χ (ConstFam.wVal p.w y J J')))
  refine ⟨g, ⟨b₀, fun χ => corr_of_val D₁.P.isLB fun y J' hJ' => ?_⟩, congrArg (fun q => q.left) b₁,
    fun χ => corr_of_val D₁.P.isLB fun y J' hJ' => ?_⟩
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D₀.P.isLB y
    have e := ((val_corr hJ (z₂ _) _).trans (val_one _)).symm.trans (v χ y J J' hJ hJ')
    have b₂ : 𝟙 _ ≫ g.b = 1 := (Category.id_comp _).trans b₀
    rw [b₂, _root_.mul_one, inv_mul_cancel, _root_.one_mul, mul_inv_cancel, _root_.one_mul] at e
    exact e.symm.trans (val_one _).symm
  · obtain ⟨J, hJ⟩ := DegPull.exists_good' D₀.P.isLB y
    have e := ((val_corr hJ (q₂ _) _).trans (val_pull hJ _ _ _)).symm.trans (v χ y J J' hJ hJ')
    have b₂ : 𝟙 _ ≫ g.b = ρ ≫ ν'.b := (Category.id_comp _).trans b₁
    have e' := (ConstFam.pmaps_val (h.2 χ).1 (h.2 χ).2 ρ.left hJ hJ').trans (congrArg (· * _)
      (FormalPoint.prod_gtφT ρ ν'.b χ (ConstFam.wVal p.w y J J')))
    rw [b₂] at e
    have m : ρ.left ≫ spMap (dualMap f) = (𝟙 _ ≫ spMap f) ≫ spMap (TrivSqZeroExt.fstHom A A A).toRingHom :=
      (dual_fst f).trans (by rw [Category.id_comp])
    have e'' := mul_left_cancel (e.symm.trans ((congrArg (fun r => val (ν.s (p.xe χ)) r y J) m).symm.trans e'))
    exact e''.trans ((congrArg (fun r => val (ν'.s χ) r y J') (Category.id_comp _).symm).trans
      (val_pull hJ' _ _ _).symm)
end GlobalTheory.ArcQBC
