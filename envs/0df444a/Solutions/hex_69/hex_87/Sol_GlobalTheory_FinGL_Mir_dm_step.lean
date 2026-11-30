-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.dm_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:17:09.495137+00:00
-- url     : https://prove2.me/submissions/86c24f67-413e-4667-90b9-67a3ecc79cf3

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_88.hex_fd.Thm_GlobalTheory_FinGL_Mir_finrank_eig_exchange
import Theorems.hex_29.hex_0b.Thm_GlobalTheory_FinGL_Mir_mem_pat
import Theorems.hex_67.hex_2a.Thm_GlobalTheory_FinGL_Mir_unip_mul_entry_exc
import Theorems.hex_e7.hex_c3.Thm_GlobalTheory_FinGL_Mir_edgeSum_mul
import Theorems.hex_1a.hex_c4.Thm_GlobalTheory_FinGL_Mir_exists_transv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
variable [FiniteDimensional ℂ V]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution (hψ : ψ ≠ 1) (hU : unip F n ≤ P) (Ed : Fin n → Fin n → Prop) [DecidableRel Ed]
    (hE : ∀ i j, Ed i j → j.val = i.val + 1) {a e m : Fin n} (hae : a < e) (hem : e < m) :
    dm π ψ (pat F n a e e m) (fun u => edgeSum Ed u + (u : Matrix (Fin n) (Fin n) F) a m) =
      dm π ψ (pat F n a (e + 1) (e + 1) m) (fun u => edgeSum Ed u + (u : Matrix (Fin n) (Fin n) F) a m) := by
  refine finrank_eig_exchange π hψ ((pat F n a e (e + 1) m).subgroupOf P) _ _
    (fun p => edgeSum Ed (p : GL (Fin n) F) + ((p : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a m)
    (fun p => ((p : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a e)
    (fun p => ((p : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) e m) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    rw [Subgroup.mem_subgroupOf, mem_pat] at hx hy
    rw [Subgroup.coe_mul, edgeSum_mul Ed hE hx.1 hy.1, unip_mul_entry_exc hx.1 hy.1 hae hem]
    · ring
    · intro l h1 h2 h3
      rcases lt_or_gt_of_ne h3 with h | h
      · rw [hx.2 a l h1 (Or.inl ⟨rfl, h⟩), zero_mul]
      · rw [hy.2 l m h2 (Or.inr ⟨by omega, rfl⟩), mul_zero]
  · intro x hx y hy
    rw [Subgroup.mem_subgroupOf, mem_pat] at hx hy
    exact unip_mul_entry hx.1 hy.1 hae fun l h1 h2 => by rw [hx.2 a l h1 (Or.inl ⟨rfl, h2⟩), zero_mul]
  · intro x hx y hy
    rw [Subgroup.mem_subgroupOf, mem_pat] at hx hy
    exact unip_mul_entry hx.1 hy.1 hem fun l h1 h2 => by rw [hy.2 l m h2 (Or.inr ⟨by omega, rfl⟩), mul_zero]
  · intro x
    simp only [Subgroup.mem_subgroupOf, mem_pat]
    constructor
    · exact fun h => ⟨⟨h.1, fun i j hij hz => h.2 i j hij (by omega)⟩, h.2 e m hem (by omega)⟩
    · refine fun h => ⟨h.1.1, fun i j hij hz => ?_⟩
      by_cases h' : i = e ∧ j = m
      · rw [h'.1, h'.2]; exact h.2
      · exact h.1.2 i j hij (by omega)
  · intro x
    simp only [Subgroup.mem_subgroupOf, mem_pat]
    constructor
    · exact fun h => ⟨⟨h.1, fun i j hij hz => h.2 i j hij (by omega)⟩, h.2 a e hae (by omega)⟩
    · refine fun h => ⟨h.1.1, fun i j hij hz => ?_⟩
      by_cases h' : i = a ∧ j = e
      · rw [h'.1, h'.2]; exact h.2
      · exact h.1.2 i j hij (by omega)
  · intro t
    obtain ⟨u, hu, h⟩ := exists_transv (F := F) (a := a) (e := e) (e' := e) (m := m) hae (by omega) t
    exact ⟨⟨u, hU hu.1⟩, hu, h⟩
  · intro t
    obtain ⟨u, hu, h⟩ := exists_transv (F := F) (a := a) (e := e + 1) (e' := e + 1) (m := m) hem (by omega) t
    exact ⟨⟨u, hU hu.1⟩, hu, h⟩
end GlobalTheory.FinGL.Mir
