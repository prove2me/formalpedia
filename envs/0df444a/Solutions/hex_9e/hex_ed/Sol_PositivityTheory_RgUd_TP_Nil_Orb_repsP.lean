-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.repsP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:22.425661+00:00
-- url     : https://prove2.me/submissions/2752aa20-27bc-4f7c-9172-8c93d288b61b

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_4a.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CentralizerRepresentatives_Imports
import Definitions.hex_98.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CentralizerRepresentatives_GradeColMatMulVec
import Definitions.hex_d2.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_CentralizerRepresentatives_ExistsEquivLs
import Definitions.hex_dc.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_OrbitRepresentatives_Reps0
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_00.hex_94.Thm_PositivityTheory_RgUd_T_Nil_Orb_BReps_Frame_card_le
import Theorems.hex_e1.hex_48.Thm_PositivityTheory_RgUd_T_Nil_Orb_BReps_conj_of_frames
import Theorems.hex_1a.hex_5a.Thm_PositivityTheory_RgUd_T_Nil_Orb_BReps_exists_frames
import Theorems.hex_23.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BReps_grade_of_frame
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BReps
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Orb
theorem _root_.solution : PositivityTheory.RgUd.T.Nil.Orb.Reps (k := k) := by
  classical
  intro n Z hZ c hc
  obtain ⟨M, _, L, _, hL, R, o, hF⟩ := PositivityTheory.RgUd.T.Nil.Orb.BReps.exists_frames Z hZ.1 hZ.2
  haveI := hL
  let typ : ∀ (N : Matrix (Fin n) (Fin n) k) (v : Fin n → k),
      PositivityTheory.RgUd.T.Nil.Orb.BReps.Frame Z M L R o N v →
      (M → Fin (n + 1) → Fin (n + 1) → Fin (n + 1)) := fun N v F m ℓ σ =>
    ⟨Nat.card {a : F.ι m // F.l m a = (ℓ : ℕ) ∧ F.s m a = (σ : ℕ)}, by
      haveI := F.fι m
      exact Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (F.card_le m))⟩
  let Good : (M → Fin (n + 1) → Fin (n + 1) → Fin (n + 1)) → Prop := fun θ =>
    ∃ q : Sp k n, q.1 ∈ Bz Z ∧ IsNilpotent (q.1 - c) ∧ q.2 ≠ 0 ∧
      ∃ F : PositivityTheory.RgUd.T.Nil.Orb.BReps.Frame Z M L R o (q.1 - c) q.2, typ _ _ F = θ
  refine ⟨(Finset.univ.filter Good).image
    (fun θ => if h : Good θ then Classical.choose h else ((0 : Matrix (Fin n) (Fin n) k), (0 : Fin n → k))),
    ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    have hG : Good θ := (Finset.mem_filter.1 hθ).2
    simp only [dif_pos hG]
    obtain ⟨h1, h2, h3, F, -⟩ := Classical.choose_spec hG
    refine ⟨h1, h2, h3, ?_⟩
    obtain ⟨P, w, hPw, hA⟩ := PositivityTheory.RgUd.T.Nil.Orb.BReps.grade_of_frame F
    refine ⟨P, w, hPw, ?_⟩
    intro a ha hap
    apply hA a ha
    have hca : c * a = a * c := ha c hc
    rw [mul_sub, sub_mul, hap, hca]
  · intro x hx hnil v hv
    have hcomm : ∀ z ∈ Z, z * (x - c) = (x - c) * z := by
      intro z hz
      rw [mul_sub, sub_mul, hx z hz, hZ.1 z hz c hc]
    obtain ⟨F⟩ := hF (x - c) hcomm hnil v
    have hG : Good (typ _ _ F) := ⟨(x, v), hx, hnil, hv, F, rfl⟩
    refine ⟨Classical.choose hG, ?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨typ _ _ F, Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩, dif_pos hG⟩
    · obtain ⟨h1, h2, h3, F', hF'⟩ := Classical.choose_spec hG
      obtain ⟨g, hgZ, hgN, hgv⟩ := PositivityTheory.RgUd.T.Nil.Orb.BReps.conj_of_frames F' F (by
        intro m ℓ σ hℓ hσ
        have e := congrFun (congrFun (congrFun hF' m) ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)
          ⟨σ, Nat.lt_succ_of_le hσ⟩
        exact congrArg Fin.val e)
      refine ⟨g, hgZ, ?_⟩
      have hcg : c * (g : Matrix (Fin n) (Fin n) k) = g * c := hgZ c hc
      have e : (g : Matrix (Fin n) (Fin n) k) * (Classical.choose hG).1 = x * g := by
        have h4 := hgN
        rw [mul_sub, sub_mul, ← hcg] at h4
        exact sub_left_inj.mp h4
      show ((g : Matrix (Fin n) (Fin n) k) * (Classical.choose hG).1 *
          ((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k),
          (g : Matrix (Fin n) (Fin n) k) *ᵥ (Classical.choose hG).2) = (x, v)
      rw [e, mul_assoc, Units.mul_inv, mul_one, hgv]
end PositivityTheory.RgUd.TP.Nil.Orb
