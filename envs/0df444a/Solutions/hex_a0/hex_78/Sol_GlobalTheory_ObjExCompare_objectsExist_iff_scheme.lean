-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.objectsExist_iff_scheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:05.030789+00:00
-- url     : https://prove2.me/submissions/e6249499-7318-4914-9dcc-cef00cdbdaa2

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_e9.hex_04.Thm_GlobalTheory_ObjExCompare_win_iff
import Theorems.hex_6b.hex_23.Thm_GlobalTheory_ObjExCompare_winOK_iff
import Theorems.hex_a1.hex_09.Thm_GlobalTheory_ObjExCompare_card_codeOf
import Theorems.hex_de.hex_fe.Thm_GlobalTheory_ObjExCompare_exists_codeOf
import Theorems.hex_25.hex_a9.Thm_GlobalTheory_ObjExCompare_level_primes_admissible
import Theorems.hex_bc.hex_f5.Thm_GlobalTheory_ObjExCompare_hyp_second_iff
import Theorems.hex_63.hex_7a.Thm_GlobalTheory_ObjExCompare_over_iff
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_ObjExCompare_range_over_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_44.hex_9e.Thm_Formalism_HC_Frame_val_ofNat_of_lt
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fd.hex_a4.Thm_Formalism_MainNotions_FamCore_level_primes_admissible
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution (Q : PtProp) : ObjectsExist Q ↔ Scheme second Q := by
  constructor
  · rintro ⟨Cdg, h0, h⟩
    refine ⟨1 / 52, Cdg, by norm_num, fun _ => le_rfl, h0, fun eps h1 _ h3 C8 h4 => ?_⟩
    obtain ⟨K0, h⟩ := h eps h1 h3 C8 h4
    refine ⟨K0, fun C5 c6 Cb => ⟨K0, fun _ => rfl, fun C hC h8 hL => ?_⟩⟩
    obtain ⟨c1, h⟩ := h C hC h8 hL
    refine ⟨c1, fun cD hcD => ?_⟩
    obtain ⟨c2, h⟩ := h cD hcD
    refine ⟨c2, fun ch hch => ?_⟩
    obtain ⟨x0, h⟩ := h ch hch
    refine ⟨Cdg, x0, fun _ => rfl, fun s R H q0 bs a b M c hs hx hR hH hw hM hc => ?_⟩
    have hA := (hyp_second_iff C C5 c6 Cb s H q0 bs).1 hH
    obtain ⟨off, h⟩ := h s hs hx R hR H q0 _ hA _ _ ((winOK_iff C s H a b).1 hw) (codeOf c hc) ((card_codeOf c hc).trans hM)
    refine ⟨off, fun u0 hu => ?_⟩
    obtain ⟨T, p, hO, -, hV, hQ, hP, hTr, hD⟩ := h (R.ofNat u0)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (over_iff hA _ _ c hc off _ p).1 ⟨T, hO⟩
    rw [Formalism.HC.Frame.val_ofNat_of_lt R.toFrame hu] at a3 a6
    simp only [Formalism.HC.Frame.ofNat_val] at a3
    have hrg := (range_over_iff hC hO).1 hTr
    exact ⟨p, a1, hV, a2, a3, a4, a5, fun _ => a6, fun h => absurd h (by simp [second]), hQ, hP, hrg.1, hrg.2, hD⟩
  · rintro ⟨ε0, Cdg, -, he, h0, h⟩
    refine ⟨Cdg, h0, fun eps h1 h3 C8 h4 => ?_⟩
    obtain ⟨K0, h⟩ := h eps h1 (h3.le.trans (he rfl)) h3 C8 h4
    refine ⟨K0, fun C hC h8 hL => ?_⟩
    obtain ⟨K1, hK, h⟩ := h 0 0 0
    rw [hK rfl] at h
    obtain ⟨c1, h⟩ := h C hC h8 hL
    refine ⟨c1, fun cD hcD => ?_⟩
    obtain ⟨c2, h⟩ := h cD hcD
    refine ⟨c2, fun ch hch => ?_⟩
    obtain ⟨Cdg', x0, hd, h⟩ := h ch hch
    rw [hd rfl] at h
    refine ⟨x0, fun s hs hx R hR H q0 bs hH a b hw code hM => ?_⟩
    obtain ⟨M, c, hc, rfl⟩ : ∃ (M : ℕ) (c : Fin M → Fin (R.k - 2) → Bool) (hc : Function.Injective c), codeOf c hc = code :=
      ⟨_, exists_codeOf code⟩
    obtain ⟨off, h⟩ := h s R H q0 bs _ _ M c hs hx hR ((hyp_second_iff C 0 0 0 s H q0 bs).2 hH) ((win_iff C s H a b).1 hw)
      ((card_codeOf c hc).symm.trans hM) hc
    refine ⟨off, fun u0 => ?_⟩
    obtain ⟨p, a1, a2, a3, a4, a5, a6, a7, -, a9, a10, a11, a12, a13⟩ := h u0.val (Formalism.HC.Frame.A.val_lt u0)
    obtain ⟨T, hO⟩ := (over_iff hH a b c hc off u0 p).2 ⟨a1, a3, a4, a5, a6, a7 rfl⟩
    exact ⟨T, p, hO, level_primes_admissible p.L, a2, a9, a10, (range_over_iff hC hO).2 ⟨a11, a12⟩, a13⟩
end GlobalTheory.ObjExCompare
