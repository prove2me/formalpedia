-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA.ident_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:29.207525+00:00
-- url     : https://prove2.me/submissions/71a9c99b-7925-4d44-b7a0-d2b57c562f89

import Mathlib
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Definitions.hex_6b.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInA
import Theorems.hex_ab.hex_23.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_fs
import Theorems.hex_69.hex_36.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_q_mk
import Theorems.hex_89.hex_39.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_sendsTo_trans
import Theorems.hex_70.hex_0f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_sendsTo_refl_trans
import Theorems.hex_f9.hex_d6.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_zhat__40d47f08a629
import Theorems.hex_fc.hex_ce.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LocInA_locInA_dl__fcde43414039
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open scoped Classical
open Formalism.MainNotions.S Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
variable (e : V ≃ₗ[E] V) (hiso : ∀ v w, H.h (e v) (e w) = H.h v w)
variable {r : ℕ} (t₁ : Loc.Term V M r) {f₂' f₃' : Fin (r + 1) → V} (hf : ∀ a, e (t₁.f a) = t₁.f a)
  (hf' : ∀ b, e (f₂' b) = f₃' b) (hX : ∀ v ∈ H.perp (H.X t₁.f), e v - v ∈ H.X t₁.f)
include hiso
include hf hf' hX
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
theorem _root_.solution (φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂')
    (hI : H.Ident t₁ ⟨⊥, t₁.f, f₂', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) φ') :
    H.Ident t₁ ⟨⊥, t₁.f, f₃', t₁.T, t₁.T'⟩ (LinearEquiv.refl E _) (φ'.trans (qE H e hiso hf')) := by
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := hI
  have hz := locInA_zhat' H e hiso t₁ hf hf'
  have hd : ∀ l, H.Dl t₁.f f₃' l = H.Dl t₁.f f₂' l := fun l => locInA_dl' H e hiso t₁ hf hf' l
  have hom' : H.om' t₁.f f₃' = e (H.om' t₁.f f₂') := by
    simp only [Loc.HermSp.om', hz, map_sum, map_smul, hf']
  have hom : H.om t₁.f f₃' = e (H.om t₁.f f₂') := by
    simp only [Loc.HermSp.om, hz, map_sum, map_smul, hf]
  have h21 : ∀ y ∈ H.Xp t₁.f ⊔ H.Xp f₃', e.symm y ∈ H.Xp t₁.f ⊔ H.Xp f₂' := by
    intro y hy
    have key : H.Xp t₁.f ⊔ H.Xp f₃' ≤ (H.Xp t₁.f ⊔ H.Xp f₂').comap (e.symm : V →ₗ[E] V) := by
      refine sup_le ?_ ?_
      · show Submodule.span E (Set.range t₁.f) ≤ _
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        show e.symm (t₁.f a) ∈ H.Xp t₁.f ⊔ H.Xp f₂'
        rw [locInA_fs H e hiso t₁ hf a]
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩)
      · show Submodule.span E (Set.range f₃') ≤ _
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        show e.symm (f₃' b) ∈ H.Xp t₁.f ⊔ H.Xp f₂'
        rw [locInA_fs' H e hiso hf' b]
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨b, rfl⟩)
    exact key hy
  refine ⟨i1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y x₂ y₂ hx hy
    have hp1 : e.symm (x₂ : V) ∈ H.perp (H.X f₂') :=
      perp_map_symm H e hiso _ _ (locInA_X' H e hiso hf') x₂.2
    have hp2 : e.symm (y₂ : V) ∈ H.perp (H.X f₂') :=
      perp_map_symm H e hiso _ _ (locInA_X' H e hiso hf') y₂.2
    have hx' : φ' (H.mkW t₁.f' x) = H.mkW f₂' ⟨e.symm x₂, hp1⟩ := by
      apply (qE H e hiso hf').injective
      rw [locInA_q_mk H e hiso hf' ⟨e.symm x₂, hp1⟩ x₂ (e.apply_symm_apply _).symm]
      exact hx
    have hy' : φ' (H.mkW t₁.f' y) = H.mkW f₂' ⟨e.symm y₂, hp2⟩ := by
      apply (qE H e hiso hf').injective
      rw [locInA_q_mk H e hiso hf' ⟨e.symm y₂, hp2⟩ y₂ (e.apply_symm_apply _).symm]
      exact hy
    rw [← i2 x y _ _ hx' hy']
    show H.h (x₂ : V) y₂ = H.h (e.symm (x₂ : V)) (e.symm (y₂ : V))
    rw [← hiso (e.symm (x₂ : V)) (e.symm (y₂ : V)), LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · intro w hw
    obtain ⟨w₂, hw₂, s1, s2⟩ := i3 w hw
    exact ⟨e w₂, perp_map H e hiso _ _ h21 hw₂, sendsTo_refl_trans H e hiso t₁ hf hX 1 1 w w₂ s1,
      sendsTo_trans H e hiso t₁ hf' φ' 1 1 w w₂ s2⟩
  · show H.SendsTo (LinearEquiv.refl E (H.Wb t₁.f)).toLinearMap (H.Dl t₁.f f₃' (r + 1))
      (H.Dl t₁.f t₁.f' (r + 1)) (H.om' t₁.f t₁.f') (H.om' t₁.f f₃')
    rw [hd, hom']
    exact sendsTo_refl_trans H e hiso t₁ hf hX _ _ _ _ i4
  · show H.SendsTo (φ'.trans (qE H e hiso hf')).toLinearMap (M.L.cj (H.Dl t₁.f f₃' (r + 1)))
      (M.L.cj (H.Dl t₁.f t₁.f' (r + 1))) (H.om t₁.f t₁.f') (H.om t₁.f f₃')
    rw [hd, hom]
    exact sendsTo_trans H e hiso t₁ hf' φ' _ _ _ _ i5
  · show H.Dl t₁.f t₁.f' r * H.Dl t₁.f f₃' (r + 1) = H.Dl t₁.f f₃' r * H.Dl t₁.f t₁.f' (r + 1)
    rw [hd, hd]
    exact i6
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LocInA
