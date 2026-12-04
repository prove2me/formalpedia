-- Prove2me | solution 1 for GlobalTheory.SplitHeckeAdj.side_adj_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:26:45.651398+00:00
-- url     : https://prove2.me/submissions/63e11dc5-6155-4dd3-9b79-00f6e42223d3

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_20.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresDoubleCosetAdjointCommuteStatement
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Theorems.hex_34.hex_c7.Thm_GlobalTheory_SplitHeckeAdj_splitOff_conj
import Theorems.hex_71.hex_8f.Thm_GlobalTheory_SplitHeckeAdj_off_of_splitOff
import Theorems.hex_76.hex_5e.Thm_GlobalTheory_SplitHeckeAdj_idem_conj
import Theorems.hex_4e.hex_d1.Thm_GlobalTheory_SplitHeckeAdj_suppAt_conj
import Theorems.hex_58.hex_0b.Thm_GlobalTheory_SplitHeckeAdj_norm_chi
import Theorems.hex_ab.hex_ac.Thm_GlobalTheory_SplitHeckeAdj_local_group
import Theorems.hex_64.hex_4b.Thm_GlobalTheory_SplitHeckeAdj_isDC_of_mem
import Theorems.hex_de.hex_c9.Thm_GlobalTheory_SplitHeckeAdj_dcOp_comm_of_commute
import Theorems.hex_9d.hex_0f.Thm_GlobalTheory_SplitHeckeAdj_hecke_conj
import Theorems.hex_ca.hex_ae.Thm_GlobalTheory_SplitHeckeAdj_loc_supp
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_7d.Thm_GlobalTheory_DoubleCosetComm_dcOp_comm_and_card
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_50.hex_84.Thm_GlobalTheory_SplitPlace_hecke_conj
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_SplitPlace_suppAt_conj
import Theorems.hex_8e.hex_d2.Thm_GlobalTheory_T_classPres_doubleCoset_adjoint_commute
import Theorems.hex_5f.hex_71.Thm_GlobalTheory_T_supported_subgroup_split_commute_primeIdempotents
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
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHeckeAdj
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.SplitHeckeAdj
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1) {Pl0 : Type}
    (pl : Pl0 → Formalism.L2.DIV.Pl D.host.E) (ok : Set Pl0) (Sp : Set (Formalism.L2.DIV.Pl D.host.E))
    (hok : ∀ P, P ∈ ok ↔ Bridge.SplitOff (pl P) Sp) (honto : ∀ PP, Bridge.SplitOff PP Sp → ∃ P, pl P = PP)
    (hS : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ∈ Sp) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (ρ : GQ V →* Module.End ℂ W) (hρ : ∀ γ u u', inner ℂ (ρ γ u) (ρ γ u') = inner ℂ u u')
    {K : Type} [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ) (S : Formalism.L2.DIV.CSD K)
    (Pr : Bridge.ClassPres (Bridge.ratF V) S σ ρ (levEnv V β L).J (levEnv V β L).χ)
    (op : ok × ℕ → Module.End K S.Forms)
    (T : Bridge.HeckeTie (Bridge.ratF V) Pr op (fun i => 1 ≤ i.2 ∧ i.2 ≤ V.rank) (isTEnv V pl ok) (isLocEnv V pl ok))
    (h0 : ∀ P, op (P, 0) = 1 ∧ ∀ k, V.rank < k → op (P, k) = 0) :
    (∀ i, ∃ i', ∀ f g : S.Forms, S.csum (op i f : S.Cl → S.V) (g : S.Cl → S.V) =
      S.csum (f : S.Cl → S.V) (op i' g : S.Cl → S.V)) ∧ Formalism.L2.Col.PairComm op := by
  have hout : ∀ i : ok × ℕ, ¬ (1 ≤ i.2 ∧ i.2 ≤ V.rank) → op i = 1 ∨ op i = 0 := by
    rintro ⟨P, k⟩ h
    by_cases hk : k = 0
    · subst hk; exact Or.inl (h0 P).1
    · exact Or.inr ((h0 P).2 k (by simp only at h; omega))
  have key : ∀ i : ok × ℕ, 1 ≤ i.2 ∧ i.2 ≤ V.rank → ∃ i' : ok × ℕ, ∀ j : ok × ℕ, 1 ≤ j.2 ∧ j.2 ≤ V.rank →
      (∀ f g : S.Forms, S.csum (op i f : S.Cl → S.V) (g : S.Cl → S.V) =
        S.csum (f : S.Cl → S.V) (op i' g : S.Cl → S.V)) ∧ Commute (op i) (op j) := by
    intro i hi
    have hx := T.hx_ok i hi hi.2
    obtain ⟨α, hα, hxα⟩ := hx
    have hα0 := hα
    obtain ⟨e, -, he, -⟩ := hα0
    have hsp := (hok _).1 i.1.2
    obtain ⟨P', hP'⟩ := honto _ (splitOff_conj hsp)
    have hP'ok : P' ∈ ok := (hok _).2 (hP' ▸ splitOff_conj hsp)
    let i' : ok × ℕ := (⟨P', hP'ok⟩, i.2)
    have hi' : 1 ≤ i'.2 ∧ i'.2 ≤ V.rank := hi
    have hx' := T.hx_ok i' hi' hi'.2
    obtain ⟨α', hα', hxα'⟩ := hx'
    have hα'' : IsHeckeAt V (Formalism.DivisionValues.conjPl (pl i.1)) i.2 α' := hP' ▸ hα'
    have hl := local_group V β Λ L hβ (pl i.1) e he fun PP h => off_of_splitOff hsp PP (hS PP h)
    obtain ⟨Lc, l1, l2, l3, l4, l5⟩ := hl
    have hc := hecke_conj V he hα hα''
    obtain ⟨a, ha, b, hb, hab⟩ := hc
    have e1 : T.hx i = fin V α⁻¹ := Subtype.ext hxα
    have e2 : T.hx i' = fin V α'⁻¹ := Subtype.ext hxα'
    have hDC' : Bridge.IsDC (levEnv V β L).J (T.hx i)⁻¹ (T.hA i') := by
      refine isDC_of_mem (Subgroup.inv_mem _ (l5 b hb)) (Subgroup.inv_mem _ (l5 a ha)) ?_ (T.hDC i' hi')
      rw [e1, e2, hab]
      simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
    have hA : ∀ x ∈ T.hA i, ∃ g, SuppAt e V g ∧ fin V g = x := fun x hx => loc_supp V (T.hA_loc i hi x hx) he
    have hAL : ∀ x ∈ T.hA i, x ∈ Lc := fun x hx => by
      obtain ⟨g, hg, rfl⟩ := hA x hx
      exact l1 g hg
    have he' : IsIdemAt (cA D e) (pl i'.1) := by
      have := idem_conj V he
      rw [← hP'] at this
      exact this
    have hAL' : ∀ x ∈ T.hA i', x ∈ Lc := fun x hx => by
      obtain ⟨g, hg, rfl⟩ := loc_supp V (T.hA_loc i' hi' x hx) he'
      exact l1 g ((suppAt_conj V he g).1 hg)
    refine ⟨i', fun j hj => ?_⟩
    have main := GlobalTheory.T.classPres_doubleCoset_adjoint_commute (Bridge.ratF V) S σ ρ (levEnv V β L).J (levEnv V β L).χ Pr Lc (T.hx i) (T.hA i) (T.hA i')
      (T.hA j) (op i) (op i') (op j) hρ (norm_chi V β Λ L hβ) l2 l3 hAL hAL' (T.hDC i hi) hDC' (T.op_eq i hi)
      (T.op_eq i' hi') (T.op_eq j hj)
    refine ⟨main.1, main.2 fun F hF => ?_⟩
    have hy := T.hx_ok j hj hj.2
    obtain ⟨-, ⟨e', -, he', -⟩, -⟩ := hy
    have hB : ∀ x ∈ T.hA j, ∃ g, SuppAt e' V g ∧ fin V g = x := fun x hx => loc_supp V (T.hA_loc j hj x hx) he'
    have h01 := (GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).2.2.1 _ e _ (Or.inl ⟨he, rfl⟩)
    have h02 := h01.2.2.2.2 _ e' _ (Or.inl ⟨he', rfl⟩)
    rcases h02 with h02 | h02
    · refine dcOp_comm_of_commute (fun x hx y hy => ?_) F
      obtain ⟨g, hg, rfl⟩ := hA x hx
      obtain ⟨g', hg', rfl⟩ := hB y hy
      exact (((GlobalTheory.T.supported_subgroup_split_commute_primeIdempotents V).1 _ h01.1 h01.2.1).2.2 _ g g' h02 hg hg').map (fin V)
    · have hBL : ∀ x ∈ T.hA j, x ∈ Lc := fun x hx => by
        obtain ⟨g, hg, rfl⟩ := hB x hx
        refine l1 g ?_
        unfold SuppAt at hg ⊢
        rw [← h02.1]
        exact hg
      refine (GlobalTheory.DoubleCosetComm.dcOp_comm_and_card (levEnv V β L).J Lc (levEnv V β L).χ (T.hx i) (T.hx j) (T.hA i)
        (T.hA j) (T.hA i') F l2 l3 l4 hAL hBL hAL' (T.hDC i hi) (T.hDC j hj) hDC' fun k h => ?_).1
      have := hF 1 h k
      rwa [map_one, map_one, one_mul, Module.End.one_apply] at this
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · by_cases hi : 1 ≤ i.2 ∧ i.2 ≤ V.rank
    · obtain ⟨i', h⟩ := key i hi
      exact ⟨i', (h i hi).1⟩
    · refine ⟨i, fun f g => ?_⟩
      rcases hout i hi with h | h
      · rw [h]; rfl
      · rw [h]; simp [Formalism.L2.DIV.CSD.csum]
  · by_cases hi : 1 ≤ i.2 ∧ i.2 ≤ V.rank
    · by_cases hj : 1 ≤ j.2 ∧ j.2 ≤ V.rank
      · obtain ⟨i', h⟩ := key i hi
        exact (h j hj).2
      · rcases hout j hj with h | h <;> rw [h]
        exacts [Commute.one_right _, Commute.zero_right _]
    · rcases hout i hi with h | h <;> rw [h]
      exacts [Commute.one_left _, Commute.zero_left _]
end GlobalTheory.SplitHeckeAdj
