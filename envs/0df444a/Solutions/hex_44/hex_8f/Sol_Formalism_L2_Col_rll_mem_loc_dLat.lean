-- Prove2me | solution 1 for Formalism.L2.Col.rll_mem_loc_dLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:18:51.241365+00:00
-- url     : https://prove2.me/submissions/60673613-9404-4fa4-b910-9ee93b0c7736

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Theorems.hex_75.hex_9c.Thm_Formalism_L2_Col_rll_mem_dLat
import Theorems.hex_67.hex_33.Thm_Formalism_L2_Col_rll_single_inclV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] (n : ℕ) [NeZero n]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (c : E) (hc0 : c ≠ 0) (z : Fin n → E ⊗[F] v.adicCompletion F) :
    z ∈ Formalism.L2.Herm.locL v (rll_dLat n c) ↔ (∀ i, i ≠ lastIdx n → z i ∈ Formalism.BasicNotions.intV E v) ∧
      inclE (F := F) (v.adicCompletion F) c * z (lastIdx n) ∈ Formalism.BasicNotions.intV E v := by
  have hO : ∀ e ∈ intOE E, inclE (F := F) (v.adicCompletion F) e ∈ Formalism.BasicNotions.intV E v := by
    intro e he
    show _ ∈ Subring.closure _
    exact Subring.subset_closure (Set.mem_union_left _ ⟨⟨e, he⟩, rfl⟩)
  constructor
  · intro hz
    change z ∈ Submodule.span (Formalism.BasicNotions.intV E v)
      ((fun x : Fin n → E => fun i => inclE (F := F) (v.adicCompletion F) (x i)) ''
        (rll_dLat n c : Set (Fin n → E))) at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      rw [SetLike.mem_coe, rll_mem_dLat] at hx
      refine ⟨fun i hi => hO _ (hx.1 i hi), ?_⟩
      rw [← map_mul]
      exact hO _ hx.2
    | zero =>
      refine ⟨fun i _ => ?_, ?_⟩
      · rw [Pi.zero_apply]; exact zero_mem _
      · rw [Pi.zero_apply, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy =>
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Pi.add_apply]; exact add_mem (hx.1 i hi) (hy.1 i hi)
      · rw [Pi.add_apply, mul_add]; exact add_mem hx.2 hy.2
    | smul s x _ hx =>
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul]; exact mul_mem s.2 (hx.1 i hi)
      · rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, mul_left_comm]; exact mul_mem s.2 hx.2
  · rintro ⟨h1, h2⟩
    change z ∈ Submodule.span (Formalism.BasicNotions.intV E v)
      ((fun x : Fin n → E => fun i => inclE (F := F) (v.adicCompletion F) (x i)) ''
        (rll_dLat n c : Set (Fin n → E)))
    have hz : z = ∑ i, Pi.single i (z i) := by
      first
        | exact (Finset.univ_sum_single z).symm
        | (funext j; simp [Finset.sum_apply, Pi.single_apply])
    rw [hz]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hgen : ∀ e : E, (Pi.single i e : Fin n → E) ∈ rll_dLat n c →
        (Pi.single i (inclE (F := F) (v.adicCompletion F) e) : Fin n → E ⊗[F] v.adicCompletion F) ∈
          Submodule.span (Formalism.BasicNotions.intV E v)
            ((fun x : Fin n → E => fun i => inclE (F := F) (v.adicCompletion F) (x i)) ''
              (rll_dLat n c : Set (Fin n → E))) := by
      intro e he
      rw [← rll_single_inclV]
      exact Submodule.subset_span ⟨_, he, rfl⟩
    by_cases hi : i = lastIdx n
    · subst hi
      have e1 : (Pi.single (lastIdx n) (z (lastIdx n)) : Fin n → E ⊗[F] v.adicCompletion F) =
          (⟨_, h2⟩ : Formalism.BasicNotions.intV E v) • Pi.single (lastIdx n) (inclE (F := F) (v.adicCompletion F) c⁻¹) := by
        funext j
        rcases eq_or_ne j (lastIdx n) with rfl | hj
        · rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, Subring.smul_def, smul_eq_mul]
          show _ = (inclE (F := F) (v.adicCompletion F) c * z (lastIdx n)) * inclE (F := F) (v.adicCompletion F) c⁻¹
          rw [mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]
      rw [e1]
      refine Submodule.smul_mem _ _ (hgen _ ?_)
      rw [rll_mem_dLat]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
      · rw [Pi.single_eq_same, mul_inv_cancel₀ hc0]; exact one_mem _
    · have e2 : (Pi.single i (z i) : Fin n → E ⊗[F] v.adicCompletion F) =
          (⟨_, h1 i hi⟩ : Formalism.BasicNotions.intV E v) • Pi.single i (inclE (F := F) (v.adicCompletion F) 1) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, Subring.smul_def, smul_eq_mul,
            map_one, mul_one]
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, smul_zero]
      rw [e2]
      refine Submodule.smul_mem _ _ (hgen _ ?_)
      rw [rll_mem_dLat]
      refine ⟨fun j _ => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]; exact one_mem _
        · rw [Pi.single_eq_of_ne hj]; exact zero_mem _
      · rw [Pi.single_eq_of_ne (fun e => hi e.symm), mul_zero]; exact zero_mem _
end Formalism.L2.Col
