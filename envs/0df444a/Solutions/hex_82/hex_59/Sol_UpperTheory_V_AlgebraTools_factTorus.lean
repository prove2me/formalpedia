-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.factTorus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:39.432983+00:00
-- url     : https://prove2.me/submissions/12bad8fc-b8c6-4dc6-9ee2-57c1a0e09cac

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_22.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactTorus
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_ef.hex_cc.Thm_GlobalTheory_IwahoriTraceProof_conj_mem_unipB
import Theorems.hex_58.hex_60.Thm_GlobalTheory_IwahoriTraceProof_conj_mem_unipBLower
import Theorems.hex_e9.hex_e4.Thm_GlobalTheory_IwahoriTraceProof_diag_mul_mul_diag
import Theorems.hex_99.hex_9b.Thm_GlobalTheory_IwahoriTraceProof_mem_unipBLower
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_c1.hex_ac.Thm_GlobalTheory_SmGL_iwahori_le_KO
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_a2.hex_7f.Thm_GlobalTheory_StepData_intM_of_mem_KO
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_StepData_mem_KOne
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


section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
open GlobalTheory.IwahoriTraceProof
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem inf_U (C : Subgroup 𝓀[k]ˣ) : unipB k (Fin n) ⊓ iwC k n C = unipO k n :=
  le_antisymm (inf_le_inf_left _ ((iwC_le C).trans (iwahori_le_KO k _))) (le_inf inf_le_left (unipO_le C))
private theorem inf_L (C : Subgroup 𝓀[k]ˣ) :
    unipBLower k (Fin n) ⊓ iwC k n C = unipBLower k (Fin n) ⊓ KOne k (Fin n) := by
  refine le_antisymm (fun c hc => ⟨hc.1, GlobalTheory.StepData.mem_KOne.2 fun i j => ?_⟩) (inf_le_inf_left _ (KOne_le C))
  obtain ⟨h2, h3⟩ := mem_unipBLower.1 hc.1
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h2 i j h, one_apply_ne h.ne]
  · simp [h3 i]
  · simpa [one_apply_ne h.ne'] using (mem_iwahori.1 (iwC_le C hc.2)).2 i j h
private theorem dom_le {t : Fin n → kˣ} (ht : Dom t) {i j : Fin n} (h : i ≤ j) :
    valuation k ((t i * (t j)⁻¹ : kˣ) : k) ≤ 1 := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
  exact mul_inv_le_one_of_le₀ (ht i j h) zero_le
private theorem dom_U {t : Fin n → kˣ} (ht : Dom t) :
    ∀ u ∈ unipO k n, diagT k (Fin n) t * u * (diagT k (Fin n) t)⁻¹ ∈ unipO k n := by
  have key : ∀ u ∈ unipO k n, GlobalTheory.StepData.IntM
      (diagT k (Fin n) t * u * (diagT k (Fin n) t)⁻¹).val := fun u hu i j => by
    rw [← map_inv, diag_mul_mul_diag]
    rcases lt_or_ge j i with h | h
    · rw [((mem_unipB k).1 hu.1).1 i j h, mul_zero]
      exact zero_mem _
    · exact mul_mem (dom_le ht h) (GlobalTheory.StepData.intM_of_mem_KO hu.2 i j)
  intro u hu
  refine ⟨conj_mem_unipB _ hu.1, GlobalTheory.StepData.mem_KO.2 ⟨key u hu, ?_⟩⟩
  convert key _ (inv_mem hu) using 2
  group
private theorem dom_L {t : Fin n → kˣ} (ht : Dom t) :
    ∀ u ∈ unipBLower k (Fin n) ⊓ KOne k (Fin n),
      (diagT k (Fin n) t)⁻¹ * u * diagT k (Fin n) t ∈ KOne k (Fin n) := by
  intro u hu
  have h1 := conj_mem_unipBLower t⁻¹ hu.1
  rw [map_inv, inv_inv] at h1
  refine GlobalTheory.StepData.mem_KOne.2 fun i j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [Matrix.sub_apply, (mem_unipBLower.1 h1).1 i j h, one_apply_ne h.ne, sub_self, map_zero, zero_lt_one]
  · simp only [Matrix.sub_apply, (mem_unipBLower.1 h1).2 i, one_apply_eq, sub_self, map_zero, zero_lt_one]
  · have h2 := GlobalTheory.StepData.mem_KOne.1 hu.2 i j
    rw [Matrix.sub_apply, one_apply_ne h.ne', sub_zero] at h2 ⊢
    rw [← map_inv, diag_mul_mul_diag, mul_comm (_ : kˣ), map_mul]
    exact (mul_le_of_le_one_left' (dom_le ht h.le)).trans_lt h2
end
end UpperTheory.V.AlgebraTools
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (C : Subgroup 𝓀[k]ˣ), ∃ F : LeviFact (iwC k n C), F.Uf = unipB k (Fin n) ∧ F.Mf = (diagT k (Fin n)).range ∧ F.Lf = unipBLower k (Fin n) ∧ F.Uf ⊓ iwC k n C = unipO k n ∧ F.Lf ⊓ iwC k n C = unipBLower k (Fin n) ⊓ KOne k (Fin n) ∧ ∀ t : Fin n → kˣ, F.NormJ (diagT k (Fin n) t) ∧ (Dom t → F.Pos (diagT k (Fin n) t)) := by
  intro k _ _ _ _ n C
  refine ⟨torFact C, rfl, rfl, rfl, inf_U C, inf_L C, fun t => ⟨?_, fun ht => ⟨⟨t, rfl⟩, fun u hu => ?_, fun l hl => ?_⟩⟩⟩
  · rintro _ ⟨⟨s, rfl⟩, hs⟩
    have e : diagT k (Fin n) t * diagT k (Fin n) s = diagT k (Fin n) s * diagT k (Fin n) t := by
      rw [← map_mul, mul_comm, map_mul]
    constructor
    · rwa [e, mul_inv_cancel_right]
    · rwa [mul_assoc, ← e, inv_mul_cancel_left]
  · exact unipO_le C (dom_U ht u (inf_U C ▸ hu))
  · exact KOne_le C (dom_L ht l (inf_L C ▸ hl))
end UpperTheory.V.AlgebraTools
