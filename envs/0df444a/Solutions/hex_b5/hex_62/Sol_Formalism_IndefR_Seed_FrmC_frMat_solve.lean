-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.frMat_solve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:15:13.652972+00:00
-- url     : https://prove2.me/submissions/c53de7dc-c0d2-41cc-88bb-69198632c95e

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_3b.hex_91.Thm_Formalism_IndefR_Seed_FrmC_colN_low
import Theorems.hex_db.hex_ba.Thm_Formalism_IndefR_Seed_FrmC_colN_high
import Theorems.hex_72.hex_09.Thm_Formalism_IndefR_Seed_FrmC_solve_pos
import Theorems.hex_8a.hex_50.Thm_Formalism_IndefR_Seed_FrmC_solve_neg
import Theorems.hex_cc.hex_1d.Thm_Formalism_IndefR_Seed_FrmC_solve_alt
import Theorems.hex_8b.hex_9e.Thm_Formalism_IndefR_Seed_FrmC_of_mulVec_single
import Theorems.hex_f8.hex_f2.Thm_Formalism_IndefR_Seed_FrmC_single_eq_svN
import Theorems.hex_c6.hex_b0.Thm_Formalism_IndefR_Seed_FrmC_mulVec_two
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
variable (O : Subring E) (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)
include n
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (hn : n = a + c) (hka : k ≤ a) (h12 : l1 + l2 = 1) (hsc0 : ∀ i, sc i ≠ 0) (hpz0 : pz ≠ 0)
    (hl1 : l1 ∈ O) (hl2 : l2 ∈ O) (hpzU : pz⁻¹ ∈ O) (hscU : ∀ i, (sc i)⁻¹ ∈ O) (b : Fin n) :
    ∃ v : Fin n → E, (∀ cc, v cc ∈ O) ∧ (frMat n k a c l1 l2 sc pz).mulVec v = Pi.single b 1 := by
  have hsingle : ∀ (p q : Fin n) (x : E), x ∈ O → (Pi.single p x : Fin n → E) q ∈ O := fun p q x hx => by
    by_cases h : q = p
    · subst h; simpa using hx
    · rw [Pi.single_eq_of_ne h]; exact O.zero_mem
  have hb := b.isLt
  by_cases hb1 : (b : ℕ) < a
  · by_cases hb0 : (b : ℕ) < k
    · refine ⟨Pi.single b 1, fun cc => hsingle _ _ _ O.one_mem, ?_⟩
      rw [frMat, of_mulVec_single]
      funext r
      rw [colN_low k a c l1 l2 sc pz hb0, single_eq_svN, mul_one]
    · refine ⟨Pi.single ⟨b + c, by omega⟩ 1, fun cc => hsingle _ _ _ O.one_mem, ?_⟩
      rw [frMat, of_mulVec_single]
      funext r
      rw [colN_high k a c l1 l2 sc pz (show k + c ≤ (b : ℕ) + c by omega), single_eq_svN, mul_one, Nat.add_sub_cancel]
  · obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + d := ⟨(b : ℕ) - a, by omega⟩
    by_cases hd1 : d < c / 2
    · refine ⟨Pi.single ⟨k + d, by omega⟩ (l2 * (sc d)⁻¹) + Pi.single ⟨k + (c - 1 - d), by omega⟩ (sc (c - 1 - d))⁻¹,
        fun cc => O.add_mem (hsingle _ _ _ (O.mul_mem hl2 (hscU _))) (hsingle _ _ _ (hscU _)), ?_⟩
      rw [frMat, mulVec_two]
      funext r
      have := congrFun (solve_pos k a c l1 l2 sc pz h12 hd1 (hsc0 d) (hsc0 _)) (r : ℕ)
      rw [single_eq_svN, hd]
      simpa only [ixPos] using this
    · by_cases hd2 : c % 2 = 1 ∧ d = c / 2
      · obtain ⟨hc, rfl⟩ := hd2
        refine ⟨Pi.single ⟨k + c / 2, by omega⟩ ((sc (c / 2))⁻¹ * pz⁻¹), fun cc => hsingle _ _ _ (O.mul_mem (hscU _) hpzU), ?_⟩
        rw [frMat, of_mulVec_single]
        funext r
        have := congrFun (solve_alt k a c l1 l2 sc pz hc hpz0 (hsc0 _)) (r : ℕ)
        rw [single_eq_svN, hd]
        simp only [ixZ] at this
        rw [← this]
        ring
      · obtain ⟨e, he⟩ : ∃ e, d = (c - c / 2) + e := ⟨d - (c - c / 2), by omega⟩
        have he1 : e < c / 2 := by omega
        refine ⟨Pi.single ⟨k + e, by omega⟩ (l1 * (sc e)⁻¹) + Pi.single ⟨k + (c - 1 - e), by omega⟩ (-(sc (c - 1 - e))⁻¹),
          fun cc => O.add_mem (hsingle _ _ _ (O.mul_mem hl1 (hscU _))) (hsingle _ _ _ (O.neg_mem (hscU _))), ?_⟩
        rw [frMat, mulVec_two]
        funext r
        have := congrFun (solve_neg k a c l1 l2 sc pz h12 he1 (hsc0 e) (hsc0 _)) (r : ℕ)
        rw [single_eq_svN, hd, show a + d = ixNeg a c e by unfold ixNeg; omega, ← this]
        simp only [Fin.val_mk]
        ring
end Formalism.IndefR.Seed.FrmC
