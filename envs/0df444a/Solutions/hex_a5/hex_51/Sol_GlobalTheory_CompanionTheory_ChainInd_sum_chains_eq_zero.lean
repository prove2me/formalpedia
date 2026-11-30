-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChainInd.sum_chains_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:21:44.551466+00:00
-- url     : https://prove2.me/submissions/45c2f8f4-f128-4e54-a160-2e2bf3c403fc

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
import Theorems.hex_c7.hex_80.Thm_GlobalTheory_CompanionTheory_ChainInd_exists_least
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {V : Type} [Fintype V] [DecidableEq V]
namespace GlobalTheory.CompanionTheory.ChainInd
theorem _root_.solution (R : V → V → Prop) (hr : ∀ x, R x x) (ht : ∀ x y z, R x y → R y z → R x z)
    (A : V → Prop) (es : V) (hes : A es) (mt : V → V) (h1 : ∀ e, R (mt e) e) (h2 : ∀ e, R (mt e) es)
    (h3 : ∀ x e, R x e → R x es → R x (mt e)) (h4 : ∀ e, A e → A (mt e))
    [DecidablePred fun s : Finset V => IsChain R (↑s : Set V) ∧ ∀ e ∈ s, A e] :
    ∑ s ∈ (Finset.univ : Finset (Finset V)).filter
      (fun s : Finset V => IsChain R (↑s : Set V) ∧ ∀ e ∈ s, A e), (-1 : ℝ) ^ s.card = 0 := by
  classical
  obtain ⟨least, hleast⟩ : ∃ least : Finset V → V, ∀ U : Finset V, U.Nonempty → IsChain R (↑U : Set V) →
      least U ∈ U ∧ ∀ x ∈ U, R (least U) x :=
    ⟨fun U => if h : U.Nonempty ∧ IsChain R (↑U : Set V) then
        Classical.choose (exists_least R hr ht U h.1 h.2) else es,
      fun U hU hcU => by
        beta_reduce
        rw [dif_pos ⟨hU, hcU⟩]
        exact Classical.choose_spec (exists_least R hr ht U hU hcU)⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset V → Finset V, ∀ s, U s = s.filter (fun x => ¬ R x es) :=
    ⟨_, fun _ => rfl⟩
  have hmem : ∀ s x, x ∈ U s ↔ x ∈ s ∧ ¬ R x es := fun s x => by rw [hU, Finset.mem_filter]
  obtain ⟨c, hc⟩ : ∃ c : Finset V → V, ∀ s, c s = if (U s).Nonempty then mt (least (U s)) else es :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Finset V → Finset V, ∀ s, g s = if c s ∈ s then s.erase (c s) else insert (c s) s :=
    ⟨_, fun _ => rfl⟩
  have hcD : ∀ s, R (c s) es := by
    intro s
    rw [hc]
    split_ifs
    · exact h2 _
    · exact hr es
  have hUg : ∀ s, U (g s) = U s := by
    intro s
    rw [hU, hU, hg]
    split_ifs with h
    · ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hx⟩, hxR⟩
        exact ⟨hx, hxR⟩
      · rintro ⟨hx, hxR⟩
        refine ⟨⟨?_, hx⟩, hxR⟩
        rintro rfl
        exact hxR (hcD s)
    · ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxR⟩
        · exact absurd (hcD s) hxR
        · exact ⟨hx, hxR⟩
      · rintro ⟨hx, hxR⟩
        exact ⟨Or.inr hx, hxR⟩
  have hcg : ∀ s, c (g s) = c s := by
    intro s
    rw [hc, hc, hUg]
  have hgg : ∀ s, g (g s) = s := by
    intro s
    by_cases h : c s ∈ s
    · have e1 : g s = s.erase (c s) := by rw [hg, if_pos h]
      have e2 : c s ∉ g s := by rw [e1]; simp
      rw [hg (g s), hcg, if_neg e2, e1, Finset.insert_erase h]
    · have e1 : g s = insert (c s) s := by rw [hg, if_neg h]
      have e2 : c s ∈ g s := by rw [e1]; exact Finset.mem_insert_self (c s) s
      rw [hg (g s), hcg, if_pos e2, e1, Finset.erase_insert h]
  refine Finset.sum_involution (fun s _ => g s) ?_ ?_ ?_ ?_
  · intro s _
    by_cases h : c s ∈ s
    · have e1 : g s = s.erase (c s) := by rw [hg, if_pos h]
      rw [← Finset.card_erase_add_one h, ← e1, pow_succ]
      ring
    · have e1 : g s = insert (c s) s := by rw [hg, if_neg h]
      rw [e1, Finset.card_insert_eq_ite, if_neg h, pow_succ]
      ring
  · intro s _ _ hEq
    by_cases h : c s ∈ s
    · have e1 : g s = s.erase (c s) := by rw [hg, if_pos h]
      have e2 : c s ∉ g s := by rw [e1]; simp
      rw [hEq] at e2
      exact e2 h
    · have e1 : g s = insert (c s) s := by rw [hg, if_neg h]
      have e2 : c s ∈ g s := by rw [e1]; exact Finset.mem_insert_self (c s) s
      rw [hEq] at e2
      exact h e2
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨_, hcs, hA⟩ := hs
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : c s ∈ s
    · have e1 : g s = s.erase (c s) := by rw [hg, if_pos h]
      rw [e1]
      exact ⟨hcs.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)),
        fun e he => hA e (Finset.mem_of_mem_erase he)⟩
    · have e1 : g s = insert (c s) s := by rw [hg, if_neg h]
      have hUc : ∀ hne : (U s).Nonempty, least (U s) ∈ U s ∧ ∀ x ∈ U s, R (least (U s)) x := fun hne =>
        hleast (U s) hne (hcs.mono (by rw [hU]; exact Finset.coe_subset.2 (Finset.filter_subset _ _)))
      rw [e1]
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert]
        refine hcs.insert fun x hx _ => ?_
        have hx' : x ∈ s := Finset.mem_coe.1 hx
        rw [hc]
        split_ifs with hne
        · obtain ⟨hu, hul⟩ := hUc hne
          have hu' := (hmem s _).1 hu
          by_cases hxR : R x es
          · right
            have hxu : x ≠ least (U s) := fun hE => hu'.2 (hE ▸ hxR)
            rcases hcs (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hu'.1) hxu with h5 | h5
            · exact h3 x _ h5 hxR
            · exact absurd (ht _ _ _ h5 hxR) hu'.2
          · left
            have hxU : x ∈ U s := (hmem s x).2 ⟨hx', hxR⟩
            exact ht _ _ _ (h1 _) (hul x hxU)
        · right
          by_contra hxR
          exact hne ⟨x, (hmem s x).2 ⟨hx', hxR⟩⟩
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · rw [hc]
          split_ifs with hne
          · obtain ⟨hu, _⟩ := hUc hne
            exact h4 _ (hA _ ((hmem s _).1 hu).1)
          · exact hes
        · exact hA e he
  · intro s _
    exact hgg s
end GlobalTheory.CompanionTheory.ChainInd
