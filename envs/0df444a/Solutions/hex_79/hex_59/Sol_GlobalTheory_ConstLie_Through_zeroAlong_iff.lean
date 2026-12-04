-- Prove2me | solution 1 for GlobalTheory.ConstLie.Through.zeroAlong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:51:37.827571+00:00
-- url     : https://prove2.me/submissions/64eb6920-c6a9-4593-a15a-c61db26a68e8

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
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
import Theorems.hex_88.hex_56.Thm_P2M_GlobalTheory_CompletePoint_prod_gt_T_c59e414e56f6
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_a7.hex_6d.Thm_P2M_GlobalTheory_FormalPoint_prod_gt_T_73e3086d88df
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {D : DegPre R}
  {D' : DegPre R'} {Φ : D'.P.A.left ⟶ D.P.A.left} (w : LB.Iso D'.P.L (D.P.L.pull Φ)) (e : D.X → D'.X)
  {T : Over (Sp R)} {T' : Over (Sp R')} (h : T'.left ⟶ T.left)
variable {w e h}
namespace GlobalTheory.ConstLie
namespace Through
theorem _root_.solution {f : Sp R' ⟶ Sp R} (gp : IsPullback Φ D'.P.A.hom D.P.A.hom f)
    (he : Function.Surjective e) {g₀ : GtPt D T} {g : GtPt D' T'} (H : Through w e h g₀ g)
    {S : Over (Sp R)} {S' : Over (Sp R')} (ρ : S ⟶ T) (ρ' : S' ⟶ T') (c : S'.left ⟶ S.left)
    (hc : ρ'.left ≫ h = c ≫ ρ.left) (σ : S.left ⟶ S'.left) (hσ : σ ≫ c = 𝟙 _) :
    ZeroAlong g₀ ρ ↔ ZeroAlong g ρ' := by
  have b₁ : (ρ' ≫ g.b).left ≫ Φ = c ≫ (ρ ≫ g₀.b).left := by
    have : g.b.left ≫ Φ = h ≫ g₀.b.left := (H 0).1 2
    rw [Over.comp_left, Over.comp_left, Category.assoc, this, reassoc_of% hc]
  have b₂ : (1 : S' ⟶ D'.P.A).left ≫ Φ = c ≫ (1 : S ⟶ D.P.A).left := by
    have : (1 : T' ⟶ D'.P.A).left ≫ Φ = h ≫ (1 : T ⟶ D.P.A).left := (H 0).1 3
    rw [← MonObj.comp_one ρ, ← MonObj.comp_one ρ', Over.comp_left, Over.comp_left, Category.assoc, this,
      reassoc_of% hc]
  have hv : ρ' ≫ g.b = 1 → ∀ x (Z : Scheme.{0}) (r : Z ⟶ S'.left) (z : Z) J J', Good D.P.L z J →
      Good D'.P.L z J' → val (g₀.s x) ((r ≫ c) ≫ ρ.left) z J = val (g.s (e x)) (r ≫ ρ'.left) z J' := by
    intro hb x Z r z J J' hJ hJ'
    have v := (H x).2 Z (r ≫ ρ'.left) z J J' hJ hJ'
    have p := prod_gtφT ρ' g.b (e x) (fun q => ConstFam.wVal w z J J' (r ≫ q))
    rw [hb, _root_.mul_one, inv_mul_cancel, _root_.one_mul, mul_inv_cancel] at p
    simp only [Category.assoc] at v ⊢
    rw [p, _root_.one_mul, hc] at v
    exact v
  constructor
  · rintro ⟨h₁, h₂⟩
    have hb : ρ' ≫ g.b = 1 := Over.OverMorphism.ext (gp.hom_ext (by rw [b₁, b₂, h₁])
      ((Over.w _).trans (Over.w _).symm))
    refine ⟨hb, fun y Z r z J' hJ' => ?_⟩
    obtain ⟨x, rfl⟩ := he y
    obtain ⟨J, hJ⟩ := ConstFam.exists_good' D.P.isLB z
    exact (hv hb x Z r z J J' hJ hJ').symm.trans (h₂ x Z _ z J hJ)
  · rintro ⟨h₁, h₂⟩
    refine ⟨Over.OverMorphism.ext ?_, fun x Z r z J hJ => ?_⟩
    · rw [h₁, b₂] at b₁
      have := congrArg (σ ≫ ·) b₁
      simp only [reassoc_of% hσ] at this
      exact this.symm
    · obtain ⟨J', hJ'⟩ := ConstFam.exists_good' D'.P.isLB z
      have v := hv h₁ x Z (r ≫ σ) z J J' hJ hJ'
      rw [Category.assoc r, hσ, Category.comp_id] at v
      exact v.trans (h₂ _ Z _ z J' hJ')
end Through
end GlobalTheory.ConstLie
