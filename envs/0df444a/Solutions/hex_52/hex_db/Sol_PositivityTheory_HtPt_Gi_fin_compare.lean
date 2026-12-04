-- Prove2me | solution 1 for PositivityTheory.HtPt.Gi.fin_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:04:39.251091+00:00
-- url     : https://prove2.me/submissions/76d7bf36-6275-4571-a168-97ee74348af1

import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Definitions.hex_15.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResAlg
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
import Definitions.hex_b8.hex_a4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
import Theorems.hex_e4.hex_10.Thm_PositivityTheory_HtPt_Gi_exists_sec
import Theorems.hex_ab.hex_eb.Thm_PositivityTheory_HtPt_Gi_exists_fun
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_36.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_BT_RegDenom_valHom_apply
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_valHom_apply
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_c2.hex_1e.Thm_PositivityTheory_HtPt_Gi_core
import Theorems.hex_13.hex_0c.Thm_PositivityTheory_HtPt_Gi_pow_pull
import Theorems.hex_4e.hex_5a.Thm_PositivityTheory_HtPt_Twhopf_sec_inj
import Theorems.hex_f9.hex_86.Thm_PositivityTheory_HtPt_Unc_sec_inj
import Theorems.hex_27.hex_fa.Thm_PositivityTheory_HtPt_Unc_valHom_apply
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_e1.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_mem
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
namespace PositivityTheory.HtPt.Gi
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    (hR : ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal R) {T T' : Type} [CommGroup T]
    [CommGroup T'] [Finite T] [Finite T'] {Γ : QFGroup R T} {Γ' : QFGroup R T'} {N : ℕ} (j : Γ.G ⟶ Γ'.G)
    (hinj : ∀ (Y) (y y' : Y ⟶ Γ.G), y ≫ j = y' ≫ j → y = y') (hker : ∀ (Y) (z : Y ⟶ Γ'.G), z ^ N = 1 ↔ ∃ y, y ≫ j = z)
    (κ : T →* T') (hk : ∀ t, Γ.pt t ≫ j = Γ'.pt (κ t)) {U : Γ.G.left.Opens} {U' : Γ'.G.left.Opens}
    (hF : Γ.IsFinOpenSub U) (hF' : Γ'.IsFinOpenSub U')
    (hU : ∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ U)
    (hU' : ∀ g : Γ'.G.left, Γ'.G.hom g = IsLocalRing.closedPoint R → g ∈ U') {H : Subgroup T} {H' : Subgroup T'}
    (hH : ∀ t, t ∈ H ↔ ∀ z, (Γ.pt t).left z ∈ U) (hH' : ∀ t, t ∈ H' ↔ ∀ z, (Γ'.pt t).left z ∈ U')
    (hB' : IsHopfOrder (Γ'.btOrder ⊤)) :
    (∀ f ∈ Γ'.btOrder ⊤, ∃ g ∈ Γ.btOrder ⊤, ∀ h ∈ H, g h = f (κ h)) ∧
    (∀ g ∈ Γ.btOrder ⊤, ∃ f ∈ Γ'.btOrder ⊤, ∀ h ∈ H, g h = f (κ h)) ∧
    ∀ f ∈ Γ'.btOrder ⊤, (∀ t, f (κ t) = 0) → ∃ g ∈ torsJ (Γ'.btOrder ⊤) N, ∀ h ∈ H', g.1 h = f h := by
  obtain ⟨r, hr, hv, hI⟩ := core j hinj hker U U' hF.finite hF'.finite hU hU'
  have inj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R _
  have mH : ∀ t ∈ H, ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U := fun t ht => (top_le_iff_mem _ _).2 ((hH t).1 ht)
  have mH' : ∀ t ∈ H', ⊤ ≤ (Γ'.pt t).left ⁻¹ᵁ U' := fun t ht => (top_le_iff_mem _ _).2 ((hH' t).1 ht)
  have hv' : ∀ t h, ∃ h', ∀ s, valAt (Γ.pt t).left U h (r s) = valAt (Γ'.pt (κ t)).left U' h' s := fun t h => by
    have := hv (Γ.pt t) h
    rwa [hk] at this
  refine ⟨fun f hf => ?_, fun g hg => ?_, fun f hf h0 => ?_⟩
  · obtain ⟨s, hs⟩ := exists_sec Γ' U' hf
    obtain ⟨g, hg, e⟩ := exists_fun Γ U hR hF hU (r s)
    refine ⟨g, hg, fun t ht => inj ?_⟩
    obtain ⟨h', e'⟩ := hv' t (mH t ht)
    rw [← e t (mH t ht), e', hs]
  · obtain ⟨s, hs⟩ := exists_sec Γ U hg
    obtain ⟨s, rfl⟩ := hr s
    obtain ⟨f, hf, e⟩ := exists_fun Γ' U' hR hF' hU' s
    refine ⟨f, hf, fun t ht => inj ?_⟩
    obtain ⟨h', e'⟩ := hv' t (mH t ht)
    rw [← hs t (mH t ht), e', e]
  · obtain ⟨s, hs⟩ := exists_sec Γ' U' hf
    have h1 : r s = 0 := sec_inj R T Γ U _ fun t h => by
      obtain ⟨h', e'⟩ := hv' t h
      rw [e', hs, h0, map_zero]
    let I : Ideal Γ(Γ'.G.left, U') :=
      { carrier := {c | ∃ g ∈ torsJ (Γ'.btOrder ⊤) N, ∀ t h, valHom (Γ'.pt t).left U' h c = algebraMap R _ (g.1 t)}
        zero_mem' := ⟨0, Ideal.zero_mem _, fun t h => by simp⟩
        add_mem' := by
          rintro a b ⟨g, hg, e⟩ ⟨g', hg', e'⟩
          exact ⟨g + g', Ideal.add_mem _ hg hg', fun t h => by simp [e, e']⟩
        smul_mem' := by
          rintro a b ⟨g, hg, e⟩
          obtain ⟨u, hu, eu⟩ := exists_fun Γ' U' hR hF' hU' a
          refine ⟨⟨u, hu⟩ * g, Ideal.mul_mem_left _ _ hg, fun t h => ?_⟩
          rw [smul_eq_mul, map_mul, e, valHom_apply, eu, ← map_mul]
          rfl }
    obtain ⟨g, hg, e⟩ := hI I (fun a c hc => by
      obtain ⟨u, hu, eu⟩ := exists_fun Γ' U' hR hF' hU' a
      refine ⟨⟨_, pow_pull hB' hu N⟩ - algebraMap R _ (u 1), Ideal.subset_span ⟨u, hu, fun t => rfl⟩, fun t h => ?_⟩
      have := hc (Γ'.pt t) h
      rw [← map_pow, ← map_one Γ'.pt] at this
      obtain ⟨hN, h1, e⟩ := this
      rw [valHom_apply, e, eu, eu, ← map_sub]
      rfl) h1
    refine ⟨g, hg, fun t ht => inj ?_⟩
    rw [← e t (mH' t ht), valHom_apply, hs]
end PositivityTheory.HtPt.Gi
