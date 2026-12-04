-- Prove2me | solution 1 for Formalism.IndefR.DiscreteSeriesPlaces.exists_enumB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:38:13.660982+00:00
-- url     : https://prove2.me/submissions/a34a6095-06c7-4ac1-bdb8-598da2f461b9

import Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Mathlib
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Theorems.hex_16.hex_0e.Thm_Formalism_IndefR_DiscreteSeriesPlaces_gap_minus
import Theorems.hex_a7.hex_46.Thm_Formalism_IndefR_DiscreteSeriesPlaces_isEnum_dual
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2b.hex_b7.Thm_Formalism_IndefR_Mult_card_false_eq
import Theorems.hex_b5.hex_12.Thm_Formalism_IndefR_Mult_card_sgA
import Theorems.hex_15.hex_24.Thm_Formalism_IndefR_Mult_lamAt_half
import Theorems.hex_c4.hex_b5.Thm_Formalism_IndefR_Mult_lamAt_strictAnti
import Theorems.hex_c5.hex_d2.Thm_Formalism_IndefR_Mult_parA_eq
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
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
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Matrix
open Formalism Formalism.IndefR Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.DiscreteSeriesPlaces
theorem _root_.solution (D : D7) (h : ℝ) (hN : D.NodeGap h) (τ : D.what₂.Tau) (n : ℕ) (hn : n = D.R.r) :
    ∃ (lam : Fin n → ℝ) (ε : Fin n → Bool), IsEnum (parB (tparRec D) 0 τ) lam ε ∧ Formalism.QuantumDeterminants.IsHCParam lam ∧
      Formalism.QuantumDeterminants.GapAtLeast ε lam h ∧ (Finset.univ.filter fun a => ε a = true).card = D.R.sigY0.1 ∧
      (Finset.univ.filter fun a => ε a = false).card = D.R.sigY0.2 := by
  subst hn
  have hb : ∀ (j j' : ℕ) (hj : j < D.R.m) (hj' : j' < D.R.m), j' = j + 1 →
      h ≤ (((D.hc τ).b ⟨j', hj'⟩ - (D.hc τ).b ⟨j, hj⟩ : ℚ) : ℝ) := by
    intro j j' hj hj' e
    subst e
    have := hN D.u₀ τ j hj'
    rwa [D.hcW_base] at this
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  obtain ⟨c, hc⟩ := D.R.m_even
  have hcnt : (Finset.univ.filter fun a : Fin D.R.r => sgA D.R (Fin.rev a) = true).card =
      (Finset.univ.filter fun a : Fin D.R.r => sgA D.R a = true).card :=
    Finset.card_equiv Fin.revPerm (by intro i; simp)
  have hA : (Finset.univ.filter fun a : Fin D.R.r => sgA D.R (Fin.rev a) = true).card = D.R.k - 1 + D.R.m / 2 :=
    hcnt.trans (card_sgA D.R)
  refine ⟨fun a => -((lamAt (D.hc τ) (Fin.rev a) : ℚ) : ℝ), fun a => sgA D.R (Fin.rev a), ?_, ?_, ?_, ?_, ?_⟩
  · show IsEnum (dualPar (parA (tparHC D _ _) 0 τ)) _ _
    rw [parA_eq]
    exact isEnum_dual (lam := fun a => ((lamAt (D.hc τ) a : ℚ) : ℝ))
      ⟨fun _ _ h => by dsimp only; exact_mod_cast lamAt_strictAnti _ h, fun a => lamAt (D.hc τ) a,
        fun _ => rfl, rfl⟩
  · refine ⟨fun a b hab => neg_lt_neg ?_, fun a => ?_⟩
    · exact_mod_cast lamAt_strictAnti (D.hc τ) (Fin.rev_lt_rev.mpr hab)
    · obtain ⟨z, hz⟩ := lamAt_half (D.hc τ) (Fin.rev a)
      refine ⟨-z - ((D.R.r : ℤ) - 1), ?_⟩
      push_cast
      linarith
  · intro a b hab
    dsimp only at hab ⊢
    have hne : (Fin.rev a : ℕ) ≠ (Fin.rev b : ℕ) := by
      intro e
      apply hab
      rw [Fin.ext e]
    have e1 : -((lamAt (D.hc τ) (Fin.rev a) : ℚ) : ℝ) - -((lamAt (D.hc τ) (Fin.rev b) : ℚ) : ℝ) =
        ((lamAt (D.hc τ) (Fin.rev b) : ℚ) : ℝ) - ((lamAt (D.hc τ) (Fin.rev a) : ℚ) : ℝ) := by ring
    rw [e1]
    cases ha : sgA D.R (Fin.rev a)
    · exact gap_minus (D.hc τ) h hb _ _ (Fin.rev a).2 (Fin.rev b).2 ha (Ne.symm hne)
    · have hbf : sgA D.R (Fin.rev b) = false := by
        rw [ha] at hab
        cases hh : sgA D.R (Fin.rev b)
        · rfl
        · exact absurd hh.symm hab
      rw [abs_sub_comm]
      exact gap_minus (D.hc τ) h hb _ _ (Fin.rev b).2 (Fin.rev a).2 hbf hne
  · rw [hA]; simp only [Ranks.sigY0, Ranks.rS]; omega
  · rw [card_false_eq, hA]; simp only [Ranks.sigY0, Ranks.rS, Ranks.r]; omega
end Formalism.IndefR.DiscreteSeriesPlaces
