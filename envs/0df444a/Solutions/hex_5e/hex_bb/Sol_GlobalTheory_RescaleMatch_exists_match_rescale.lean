-- Prove2me | solution 1 for GlobalTheory.RescaleMatch.exists_match_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:39.664198+00:00
-- url     : https://prove2.me/submissions/e7298b6f-22ef-44e9-a7d4-e0c8192023ab

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_e9.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumPullbackRescaledMatches
import Theorems.hex_61.hex_e3.Thm_GlobalTheory_RescaleMatch_genRel_rescale
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_43.hex_b4.Thm_GlobalTheory_PsiEvenPull_psiEven_pull
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_81.hex_af.Thm_GlobalTheory_TauTwist_psiEven_twist
import Theorems.hex_40.hex_dc.Thm_GlobalTheory_TauTwist_tauBimult_twist
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_exists_oAct_of_isPullDeg
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_90.hex_57.Thm_GlobalTheory_tauBimult_of_isPullDeg
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.RescaleMatch
namespace GlobalTheory.RescaleMatch
theorem _root_.solution : GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Geo.Tor.Level H) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (O' : Type) [CommRing O'] [IsDomain O'] (b : O →+* O') (a : ArcIn D l β O' b) (R : Type) [CommRing R] [IsDomain R] (f : O' →+* R) (D' : DegPre R) (hD : IsPullDeg f a.D₀ D') (u₀ : R) (uK : (FractionRing R)ˣ), (uK : FractionRing R) = algebraMap R _ u₀ → ∀ (q : D'.X → (FractionRing R)ˣ) (Φ : D'.P.A.left ⟶ a.D₀.P.A.left), Φ = PsiEvenPull.proj hD → (∀ y, q y = uK ^ (a.be (hD.xe y) (hD.xe y) / 2)) → ∃ (_ : Module (𝓞 E) (TauTwist.rescale D' q).X) (oW : letI := H.starRing; (TauTwist.rescale D' q).OAct (𝓞 E)) (he : _) (w : _) (e : _), GlobalTheory.LN.Match a f u₀ (TauTwist.rescale D' q) oW Φ he w e ∧ (∀ y, hD.xe (e y) = y) ∧ (TauTwist.rescale D' q).PsiEven ∧ (TauTwist.rescale D' q).TauBimult := by
  intro hG E _ _ _ H D l c O _ β O' _ _ b a R _ _ f D' hD u₀ uK hu q Φ hΦ hq
  subst hΦ
  letI := H.starRing
  obtain ⟨inst, o', hs, ho⟩ := exists_oAct_of_isPullDeg hG O' R f a.D₀ D' hD (𝓞 E) a.oa
  have hw := TauTwist.halfUnit_add_star H
  have ht : TauTwist.IsScalarForm (𝓞 E) fun y x : D'.X => uK ^ a.be (hD.xe y) (hD.xe x) :=
    ⟨fun y x x' => by rw [map_add, map_add, zpow_add], fun y x => by rw [a.be_symm],
      fun r y x => by rw [hs, hs, a.be_adj]; rfl⟩
  obtain rfl : q = fun y => uK ^ a.be (hD.xe y) (hD.xe (H.w0 • y)) := funext fun y => by
    have h₁ : a.be (hD.xe y) (H.bar H.w0 • hD.xe y) = a.be (hD.xe y) (H.w0 • hD.xe y) := by
      rw [← a.be_adj, a.be_symm]
    have h₂ : a.be (hD.xe y) ((H.w0 + H.bar H.w0) • hD.xe y) = a.be (hD.xe y) (hD.xe y) := by
      rw [show H.w0 + H.bar H.w0 = 1 from hw, one_smul]
    rw [add_smul, map_add, h₁] at h₂
    rw [hq, hs, ← h₂]
    congr 1
    omega
  let e : D'.X ≃ₗ[𝓞 E] a.D₀.X := { hD.xe with map_smul' := hs }
  have he : ∀ y, hD.xe (e.symm y) = y := fun y => e.apply_symm_apply y
  let oW : (TauTwist.rescale D' fun y => uK ^ a.be (hD.xe y) (hD.xe (H.w0 • y))).OAct (𝓞 E) :=
    (TauTwist.twistAct (D := D') hw ht o' :)
  have ev := TauTwist.psiEven_twist (D := D') ht H.w0 (PsiEvenPull.psiEven_pull hG _ _ f _ _ hD a.even)
  have bi := TauTwist.tauBimult_twist (D := D') hw ht (tauBimult_of_isPullDeg hG _ _ f _ _ hD a.bimult)
  refine ⟨inst, oW, hD.he, hD.w, e.symm,
    ⟨pull_grp hD, hD.w_gen, hD.w_rig, fun x => ?_, fun y => ?_, fun F _ _ _ _ uF hF huF y => ?_⟩, he, ev, bi⟩
  · have e₀ := congrArg (fun z => z.left ≫ pullback.fst a.D₀.P.A.hom (specOf f)) (ho x)
    have e₂ : ((Over.pullback (specOf f)).map (a.oa.onB.act x)).left ≫
        pullback.fst a.D₀.P.A.hom (specOf f) = pullback.fst _ _ ≫ (a.oa.onB.act x).left :=
      pullback.lift_fst _ _ _
    simp only [Over.comp_left, Category.assoc, e₂] at e₀
    exact e₀.trans (Category.assoc _ _ _).symm
  · exact (hD.c_pr (e.symm y)).trans (by rw [he])
  · have k := genRel_rescale hD (fun y => uK ^ a.be (hD.xe y) (hD.xe (H.w0 • y))) F hF (e.symm y)
    have v : algebraMap (FractionRing R) F ((uK ^ a.be (hD.xe (e.symm y)) (hD.xe (H.w0 • e.symm y)) : (FractionRing R)ˣ) :
        FractionRing R) = uF ^ (a.be y y / 2) := by
      rw [show uK ^ a.be (hD.xe (e.symm y)) (hD.xe (H.w0 • e.symm y)) = _ from hq (e.symm y), he,
        Units.val_zpow_eq_zpow_val, map_zpow₀, hu, huF]
    beta_reduce at k
    rw [v, he] at k
    exact k
end GlobalTheory.RescaleMatch
