-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU.coordU_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:13:05.807132+00:00
-- url     : https://prove2.me/submissions/c6731d94-020c-43aa-8404-940d2fbddbb1

import Definitions.hex_0e.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_MemSpanOfSharpU
import Definitions.hex_33.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryThetaVanishing_CoordUHolds
import Theorems.hex_53.hex_c5.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_mmInt_U
import Theorems.hex_25.hex_82.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_isomD_iffU
import Theorems.hex_b7.hex_51.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_kap_eq
import Theorems.hex_e9.hex_4b.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_rel_swap
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_coordW_comp
import Theorems.hex_42.hex_ac.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP
import Theorems.hex_56.hex_4c.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_gam_imageU
import Theorems.hex_d7.hex_ae.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_gam_sepU
import Theorems.hex_3e.hex_86.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_gdet_rel
import Theorems.hex_e3.hex_dd.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_h_omP_omPU
import Theorems.hex_ce.hex_99.Thm_Formalism_L2_SG_LsDatumA_isUnit_Gdet
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_50.hex_12.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5
import Theorems.hex_f3.hex_26.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_gam_imageU__5de36ab3ee82
import Theorems.hex_e3.hex_0b.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_ThetaMbeU_gam_sepU__94b85a65a2de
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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


section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
section Parts
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
private theorem Dl_swap_eq_cj_Dl (f f' : Fin (r + 1) → V) (l : ℕ) :
    H.Dl f' f l = M.L.cj (H.Dl f f' l) := by
  unfold HermSp.Dl
  split_ifs with hl
  · rw [AlgEquiv.map_det, ← Matrix.det_transpose]
    congr 1
    ext a b
    simp only [HermSp.Zhat, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
      AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    exact H.h_herm _ _
  · simp
end Parts
private theorem image_prod_map_eq_iff_image_transport_eq {A₁ A₂ B₁ B₂ C₁ C₂ D : Type*} (G₁ : Set (A₁ × B₁)) (G₂ : Set (A₂ × B₂))
    (Ψ₁ : A₁ → C₁) (Ψ₁' : C₁ → A₁) (hΨ₁ : ∀ a, Ψ₁' (Ψ₁ a) = a) (Ψ₂ : A₂ → C₂)
    (hΨ₂ : Function.Injective Ψ₂) (P₁ : B₁ → D) (P₂ : B₂ → D) (θ : A₁ → A₂) (φ : B₁ → B₂)
    (hP : ∀ b, P₂ (φ b) = P₁ b)
    (sep : ∀ p ∈ G₁, ∀ q ∈ G₂, P₂ q.2 = P₁ p.2 → q.2 = φ p.2) :
    (fun p : A₁ × B₁ => (θ p.1, φ p.2)) '' G₁ = G₂ ↔
      (fun p : C₁ × D => (Ψ₂ (θ (Ψ₁' p.1)), p.2)) '' ((fun p : A₁ × B₁ => (Ψ₁ p.1, P₁ p.2)) '' G₁) =
        (fun p : A₂ × B₂ => (Ψ₂ p.1, P₂ p.2)) '' G₂ := by
  rw [Set.image_image]
  simp only [hΨ₁]
  constructor
  · intro h
    rw [← h, Set.image_image]
    simp only [hP]
  · intro h
    ext ⟨x, y⟩
    constructor
    · rintro ⟨p, hp, hpq⟩
      have hm : (Ψ₂ (θ p.1), P₁ p.2) ∈ (fun p : A₂ × B₂ => (Ψ₂ p.1, P₂ p.2)) '' G₂ := by
        rw [← h]
        exact ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hqe⟩ := hm
      simp only [Prod.mk.injEq] at hqe hpq
      have h1 := hΨ₂ hqe.1
      have h2 := sep p hp q hq hqe.2
      rw [← hpq.1, ← hpq.2, ← h1, ← h2]
      exact hq
    · intro hq
      have hm : (Ψ₂ x, P₂ y) ∈ (fun p : A₁ × B₁ => (Ψ₂ (θ p.1), P₁ p.2)) '' G₁ := by
        rw [h]
        exact ⟨(x, y), hq, rfl⟩
      obtain ⟨p, hp, hpe⟩ := hm
      simp only [Prod.mk.injEq] at hpe
      have h1 := hΨ₂ hpe.1
      have h2 := sep p hp (x, y) hq hpe.2.symm
      refine ⟨p, hp, ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨h1, h2.symm⟩
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
theorem _root_.solution : CoordU := by
  intro F _ _ _ E _ _ _ _ M hsplit r n V _ _ H _ t₁ f₂ f₂' φ φ' hyp hDr hD₂ hZ
  obtain ⟨⟨⟨_, hF₁, hF₁', hD₁, hG₁, _⟩, _⟩, hK₂, hK₂', hId, hS, hS'⟩ := hyp
  obtain ⟨hiso, hiso', _, hom', hom, hrel⟩ := hId
  set t₂ : Term V M r := { abelian₂ := ⊥, f := f₂, f' := f₂', T := t₁.T, T' := t₁.T' } with ht₂
  have hK₁ : MainNotions.ThinScalesBound.FrameK H t₁.f t₁.T := ⟨hF₁.2.1, hF₁.2.2.1⟩
  have hK₁' : MainNotions.ThinScalesBound.FrameK H t₁.f' t₁.T' := ⟨hF₁'.2.1, hF₁'.2.2.1⟩
  have hT : t₁.T ∈ 𝒪[F] := hF₁.2.2.2.1
  have hT' : t₁.T' ∈ 𝒪[F] := hF₁'.2.2.2.1
  have hG₁u := Formalism.L2.SG.LsDatumA.isUnit_Gdet H _ _ _ _ hG₁
  have hN₁ : IsUnit (H.normE (H.Dl t₁.f t₁.f' (r + 1))) := hD₁.mul (hD₁.map M.L.cj)
  have hN₂ : IsUnit (H.normE (H.Dl f₂ f₂' (r + 1))) := hD₂.mul (hD₂.map M.L.cj)
  have e := gdet_rel H t₁.f t₁.f' f₂ f₂' t₁.T t₁.T' hrel
  have hG₂ : IsUnit (H.Gdet f₂ f₂' t₁.T t₁.T') := by
    have hm : IsUnit (H.Gdet f₂ f₂' t₁.T t₁.T' * H.normE (H.Dl t₁.f t₁.f' (r + 1))) := by
      rw [e]
      exact hN₂.mul hG₁u
    exact isUnit_of_mul_isUnit_left hm
  have hg₁ : GoodU H t₁ := ⟨hsplit, hK₁, hK₁', hD₁, hG₁u⟩
  have hg₂ : GoodU H t₂ := ⟨hsplit, hK₂, hK₂', hD₂, hG₂⟩
  have hint₂ : MMInt H t₂ := mmInt_U H hg₂ hT hT' hZ
  have hD₁s : IsUnit (H.Dl t₁.f' t₁.f (r + 1)) := by
    rw [Dl_swap_eq_cj_Dl]
    exact hD₁.map _
  have hD₂s : IsUnit (H.Dl f₂' f₂ (r + 1)) := by
    rw [Dl_swap_eq_cj_Dl]
    exact hD₂.map _
  have hnu : nuU H t₂.f t₂.f' = nuU H t₁.f t₁.f' := by
    show nuU H f₂ f₂' = nuU H t₁.f t₁.f'
    unfold nuU
    rw [h_omP_omPU H f₂ f₂' t₁.T' hK₂', h_omP_omPU H t₁.f t₁.f' t₁.T' hK₁',
      kap_eq H t₁.f t₁.f' f₂ f₂' hD₁ hD₂ hrel]
  have hnu' : nuU H t₂.f' t₂.f = nuU H t₁.f' t₁.f := by
    show nuU H f₂' f₂ = nuU H t₁.f' t₁.f
    unfold nuU
    rw [h_omP_omPU H f₂' f₂ t₁.T hK₂, h_omP_omPU H t₁.f' t₁.f t₁.T hK₁,
      kap_eq H t₁.f' t₁.f f₂' f₂ hD₁s hD₂s (rel_swap H _ _ _ _ hrel)]
  have sends1 : ∀ {g₁ g₂ : Fin (r + 1) → V} (ψ : H.Wb g₁ →ₗ[E] H.Wb g₂) (v₁ v₂ : V)
      (h₁ : v₁ ∈ H.perp (H.X g₁)) (h₂ : v₂ ∈ H.perp (H.X g₂)), H.SendsTo ψ 1 1 v₁ v₂ →
      ψ (H.mkW g₁ ⟨v₁, h₁⟩) = H.mkW g₂ ⟨v₂, h₂⟩ := by
    intro g₁ g₂ ψ v₁ v₂ h₁ h₂ hs
    simpa only [one_smul] using hs ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ rfl rfl
  have hc : ∀ w, PcU H hg₂ (φ w) = PcU H hg₁ w := by
    intro w
    unfold PcU
    refine coordW_comp H φ hiso _ _ _ _ _ _ _ _ ?_ ?_ w
    · exact sends1 _ _ _ _ _ hS
    · exact sends_omP H φ hD₁ hD₂ hom'
  have hc' : ∀ w, PcU' H hg₂ (φ' w) = PcU' H hg₁ w := by
    intro w
    unfold PcU'
    refine coordW_comp H φ' hiso' _ _ _ _ _ _ _ _ ?_ ?_ w
    · exact sends_omP' H φ' hD₁ hD₂ hom
    · exact sends1 _ _ _ _ _ hS'
  have sep := gam_sepU H hg₁ hg₂ rfl hnu φ (sends1 _ _ _ _ _ hS) (sends_omP H φ hD₁ hD₂ hom')
  have sep' := gam_sepU' H hg₁ hg₂ rfl hnu' φ' (sends1 _ _ _ _ _ hS') (sends_omP' H φ' hD₁ hD₂ hom)
  let eqv : (DDt H t₁ ≃ₗ[M.L.O] DDt H t₂) ≃
      (DDc M.L.O (M.L.cj : E →+* E) (H.Zhat t₁.f t₁.f') (algebraMap F E t₁.T) (algebraMap F E t₁.T') ≃ₗ[M.L.O]
        DDc M.L.O (M.L.cj : E →+* E) (H.Zhat f₂ f₂') (algebraMap F E t₁.T) (algebraMap F E t₁.T')) :=
    { toFun := fun θ => ((PsiU H hg₁).symm.trans θ).trans (PsiU H hg₂)
      invFun := fun ψ => ((PsiU H hg₁).trans ψ).trans (PsiU H hg₂).symm
      left_inv := fun θ => by
        ext x
        simp
      right_inv := fun ψ => by
        ext x
        simp }
  refine Nat.card_congr (Equiv.subtypeEquiv eqv ?_)
  intro θ
  simp only [Theta, ThetaC, Set.mem_setOf_eq]
  rw [isomD_iffU H hg₁ hg₂ θ]
  have key := image_prod_map_eq_iff_image_transport_eq (Gam H t₁) (Gam H t₂) (PsiU H hg₁) (PsiU H hg₁).symm
    (PsiU H hg₁).symm_apply_apply (PsiU H hg₂) (PsiU H hg₂).injective (PcU H hg₁) (PcU H hg₂) θ φ
    hc sep
  have key' := image_prod_map_eq_iff_image_transport_eq (Gam' H t₁) (Gam' H t₂) (PsiU H hg₁) (PsiU H hg₁).symm
    (PsiU H hg₁).symm_apply_apply (PsiU H hg₂) (PsiU H hg₂).injective (PcU' H hg₁) (PcU' H hg₂) θ φ'
    hc' sep'
  constructor
  · rintro ⟨_, _, hI, hGm, _⟩
    obtain ⟨hA, hB⟩ := hGm hsplit
    refine ⟨hI, ?_, ?_⟩
    · rw [← gam_imageU H hg₁]
      refine Eq.trans ?_ (gam_imageU H hg₂)
      exact key.1 hA
    · rw [← gam_imageU' H hg₁]
      refine Eq.trans ?_ (gam_imageU' H hg₂)
      exact key'.1 hB
  · rintro ⟨hI, hA, hB⟩
    refine ⟨hD₂, hint₂, hI, fun _ => ⟨?_, ?_⟩, fun g hg => ?_⟩
    · refine key.2 ?_
      rw [gam_imageU H hg₁]
      exact hA.trans (gam_imageU H hg₂).symm
    · refine key'.2 ?_
      rw [gam_imageU' H hg₁]
      exact hB.trans (gam_imageU' H hg₂).symm
    · rw [hsplit] at hg
      cases hg
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.ThetaMbeU
