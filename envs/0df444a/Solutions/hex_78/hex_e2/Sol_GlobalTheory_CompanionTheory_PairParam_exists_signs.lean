-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.exists_signs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:46.580592+00:00
-- url     : https://prove2.me/submissions/5ea9f54b-f094-4437-8147-cc422e5362bd

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {A : Type} [Finite A]
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution (ι : A → A) (hι : ∀ a, ι (ι a) = a) :
    ∃ (m : ℕ) (T : (Fin m → SignType) → Set A), (∀ e, ∀ a ∈ T e, ι a ∉ T e) ∧
      (∀ I : Set A, (∀ a ∈ I, ι a ∉ I) → ∃! e, T e = I) ∧ T 0 = ∅ ∧
      (∀ e e', T (sMeet e e') = T e ∩ T e') ∧ (∀ e e', SLe e e' → T e ⊆ T e') := by
  classical
  obtain ⟨k, ⟨q⟩⟩ := Finite.exists_equiv_fin A
  letI : Fintype A := Fintype.ofEquiv _ q.symm
  letI : LinearOrder A := LinearOrder.lift' q q.injective
  let R : Finset A := Finset.univ.filter fun a => a < ι a
  let r : Fin R.card → A := fun j => (R.equivFin.symm j : A)
  have hr : ∀ j, r j < ι (r j) := fun j => (Finset.mem_filter.1 (R.equivFin.symm j).2).2
  have hinj : Function.Injective r := fun i j h => R.equivFin.symm.injective (Subtype.ext h)
  have hsurj : ∀ a, a < ι a → ∃ j, r j = a := fun a ha =>
    ⟨R.equivFin ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩, by simp [r]⟩
  have hne : ∀ i j, r i ≠ ι (r j) := fun i j h => by
    have h1 : ι (r i) = r j := by rw [h, hι]
    have h2 := hr i
    have h3 := hr j
    rw [h1] at h2
    rw [← h] at h3
    exact lt_asymm h2 h3
  let T : (Fin R.card → SignType) → Set A := fun e =>
    {a | ∃ j, (a = r j ∧ e j = 1) ∨ (a = ι (r j) ∧ e j = -1)}
  have hpos : ∀ e j, r j ∈ T e ↔ e j = 1 := fun e j => by
    constructor
    · rintro ⟨i, ⟨h, hi⟩ | ⟨h, _⟩⟩
      · rwa [hinj h]
      · exact absurd h (hne _ _)
    · exact fun h => ⟨j, Or.inl ⟨rfl, h⟩⟩
  have hneg : ∀ e j, ι (r j) ∈ T e ↔ e j = -1 := fun e j => by
    constructor
    · rintro ⟨i, ⟨h, _⟩ | ⟨h, hi⟩⟩
      · exact absurd h.symm (hne _ _)
      · have : r j = r i := by simpa [hι] using congrArg ι h
        rwa [hinj this]
    · exact fun h => ⟨j, Or.inr ⟨rfl, h⟩⟩
  have hext : ∀ e e', T e = T e' → e = e' := fun e e' h => by
    funext j
    have h1 := hpos e j
    have h2 := hneg e j
    rw [h] at h1 h2
    rw [hpos e' j] at h1
    rw [hneg e' j] at h2
    cases he : e j <;> cases he' : e' j <;> simp_all
  refine ⟨R.card, T, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e a ⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ hc
    · have := (hneg e j).1 hc
      rw [h] at this
      exact absurd this (by decide)
    · rw [hι] at hc
      have := (hpos e j).1 hc
      rw [h] at this
      exact absurd this (by decide)
  · intro I hI
    let e : Fin R.card → SignType := fun j => if r j ∈ I then 1 else if ι (r j) ∈ I then -1 else 0
    have he : T e = I := by
      ext a
      constructor
      · rintro ⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
        · by_contra hc
          simp only [e, hc, if_false] at h
          split_ifs at h <;> exact absurd h (by decide)
        · by_contra hc
          simp only [e, hc, if_false] at h
          split_ifs at h <;> exact absurd h (by decide)
      · intro ha
        have hna := hI a ha
        rcases lt_trichotomy a (ι a) with h | h | h
        · obtain ⟨j, rfl⟩ := hsurj a h
          exact ⟨j, Or.inl ⟨rfl, by simp [e, ha]⟩⟩
        · rw [← h] at hna
          exact absurd ha hna
        · obtain ⟨j, hj⟩ := hsurj (ι a) (by rwa [hι])
          refine ⟨j, Or.inr ⟨by rw [hj, hι], ?_⟩⟩
          have h2 : ι (r j) ∈ I := by rwa [hj, hι]
          have h3 : r j ∉ I := by rwa [hj]
          simp [e, h2, h3]
    exact ⟨e, he, fun e' h => hext _ _ (h.trans he.symm)⟩
  · ext a
    simp [T]
  · intro e e'
    ext a
    constructor
    · rintro ⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
      · have h1 : e j = e' j ∧ e j = 1 := by
          by_cases hc : e j = e' j
          · simpa [sMeet, hc] using h
          · simp [sMeet, hc] at h
        exact ⟨(hpos _ _).2 h1.2, (hpos _ _).2 (h1.1 ▸ h1.2)⟩
      · have h1 : e j = e' j ∧ e j = -1 := by
          by_cases hc : e j = e' j
          · simpa [sMeet, hc] using h
          · simp [sMeet, hc] at h
        exact ⟨(hneg _ _).2 h1.2, (hneg _ _).2 (h1.1 ▸ h1.2)⟩
    · rintro ⟨⟨j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩, h2⟩
      · have h3 := (hpos _ _).1 h2
        exact ⟨j, Or.inl ⟨rfl, by simp [sMeet, h, h3]⟩⟩
      · have h3 := (hneg _ _).1 h2
        exact ⟨j, Or.inr ⟨rfl, by simp [sMeet, h, h3]⟩⟩
  · intro e e' h a
    rintro ⟨j, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩
    · exact ⟨j, Or.inl ⟨rfl, by rw [h j (by rw [h1]; decide), h1]⟩⟩
    · exact ⟨j, Or.inr ⟨rfl, by rw [h j (by rw [h1]; decide), h1]⟩⟩
end GlobalTheory.CompanionTheory.PairParam
