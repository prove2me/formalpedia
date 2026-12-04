-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocModel.good_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:11:25.299487+00:00
-- url     : https://prove2.me/submissions/29b47853-360d-4883-878f-631ee0d680c9

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
import Definitions.hex_d2.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_BasisEApply
import Definitions.hex_6f.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_DenEqOneOfForallPadicNormLeOne
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Theorems.hex_2d.hex_d2.Thm_Formalism_L2_SG_Pf_LocModel_LM_algebraMap_mem_O
import Theorems.hex_37.hex_0a.Thm_Formalism_L2_SG_Pf_LocModel_modBlocks_some
import Theorems.hex_8c.hex_8d.Thm_Formalism_L2_SG_Pf_LocModel_inGLR_of_units
import Theorems.hex_78.hex_df.Thm_P2M_Formalism_L2_SG_Pf_LocModel_unitAt_ne_zero__e68cb362c9be
import Theorems.hex_fb.hex_01.Thm_Formalism_L2_SG_Pf_LocModel_ring_inverse_pow_eq
import Theorems.hex_e5.hex_17.Thm_Formalism_L2_SG_Pf_LocModel_split_none_of_agree
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_93.hex_8d.Thm_Formalism_MainNotions_LocalModelPeriodLattices_algebraMap_mem_O
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_b1.hex_4d.Thm_PI_ProdFormulaE_Base_nontrivial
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocModel
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocModel
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp}
    {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (T T' : ℕ) {n : ℕ} (w : Point D.host.E n)
    (p : PlF D) (hA : Agree δ M p) (hsM : (M p).split = none)
    (hδ1 : δ p ∈ 𝒪[(D.s.atP p).Fp]) (hδ2 : (δ p)⁻¹ ∈ 𝒪[(D.s.atP p).Fp])
    (hUp : (D.s.atP p).ιE (uP p : D.host.E) ∈ (D.s.atP p).O ∧
      (D.s.atP p).ιE ((uP p : D.host.E)⁻¹) ∈ (D.s.atP p).O)
    (hNp : ∀ b ∈ w.1, ∀ k : Fin 3, b.1 + ((k : ℕ) : D.host.E) ≠ 0 →
      (D.s.atP p).ιE (b.1 + ((k : ℕ) : D.host.E)) ∈ (D.s.atP p).O ∧
        (D.s.atP p).ιE ((b.1 + ((k : ℕ) : D.host.E))⁻¹) ∈ (D.s.atP p).O) :
    (∀ x ∈ (M p).R, (M p).psiR x = 1) ∧ ∃ a, modPt δ T T' p w = some a ∧ (M p).InGLR a := by
  have hsD : (D.s.atP p).split = none := split_none_of_agree hA hsM
  obtain ⟨hOK, hδ0, hcj, hO, hpsi, -⟩ := hA
  have hRL : (M p).R = (M p).L.O := by simp only [Loc.Model.R, hsM]
  have hR : (M p).R = (D.s.atP p).O := hRL.trans hO
  refine ⟨fun x hx => ?_, ?_⟩
  · have hψ : (M p).psiR = (M p).L.psi0 := by simp only [Loc.Model.psiR, hsM]
    rw [hψ]
    have h1 := ((M p).L.additive_character_dual_ring 1).mpr (Subring.one_mem _) x (hRL ▸ hx)
    rwa [one_mul] at h1

  set w0 : (D.s.atP p).Ep := algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p) * (D.s.atP p).ιE (uP p : D.host.E)
    with hw0
  set w1 : (D.s.atP p).Ep := algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (δ p)⁻¹ *
    (D.s.atP p).ιE ((uP p : D.host.E)⁻¹) with hw1
  have hw01 : w0 * w1 = 1 := by
    rw [hw0, hw1, mul_mul_mul_comm, ← map_mul, ← map_mul, mul_inv_cancel₀ hδ0,
      mul_inv_cancel₀ (by exact_mod_cast unitAt_ne_zero₂ p), map_one, map_one, one_mul]
  have hw0O : w0 ∈ (D.s.atP p).O :=
    Subring.mul_mem _ (LM.algebraMap_mem_O p hδ1) hUp.1
  have hw1O : w1 ∈ (D.s.atP p).O :=
    Subring.mul_mem _ (LM.algebraMap_mem_O p hδ2) hUp.2
  have htau : tau0 p T T' = 0 := by simp only [tau0, hsD]
  have htM : ∀ ν s t, tMod δ p ν s t = w1 ^ ν * (D.s.atP p).ιE t := by
    intro ν s t
    simp only [tMod, twist, qE, hsD, Ring.inverse_one, mul_one]
    rw [ring_inverse_pow_eq hw01]
  have hbM : ∀ a s t, blkMod δ T T' p a s t = w1 ^ nu D.R.rS a (a + s - 1) * (D.s.atP p).ιE t := by
    intro a s t
    simp only [blkMod, htau, ite_self, sub_zero, htM]
  have hnt : Nontrivial (D.s.atP p).Ep := PI.ProdFormulaE.Base.nontrivial (D.s.atP p)

  have hunit : ∀ a', ∀ b ∈ w.1, UnitIn (D.s.atP p).O (blkTop δ T T' p a' b.2 b.1) := by
    intro a' b hb
    obtain ⟨t, s⟩ := b
    have ht0 : t ≠ 0 := (w.2.1 (t, s) hb).1
    have h0 := hNp (t, s) hb 0 (by simpa using ht0)
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h0
    have htt : (D.s.atP p).ιE t * (D.s.atP p).ιE t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
    by_cases hsp : a' + s - 1 = D.R.rS + 1 ∧ s = 1
    · have hnu : nu D.R.rS a' (a' + s - 1) = 0 := by unfold nu; omega
      have hb0 : blkMod δ T T' p a' s t = (D.s.atP p).ιE t := by rw [hbM, hnu, pow_zero, one_mul]
      simp only [blkTop, if_pos hsp, hb0]
      have hc : ∃ k : Fin 3, IsUnit ((D.s.atP p).ιE t + (((k : Fin 3) : ℕ) : (D.s.atP p).Ep)) :=
        ⟨0, by simpa using IsUnit.of_mul_eq_one _ htt⟩
      simp only [nSh, dif_pos hc]
      set k := hc.choose with hk
      have hku : IsUnit ((D.s.atP p).ιE t + (((k : Fin 3) : ℕ) : (D.s.atP p).Ep)) := hc.choose_spec
      have he : (D.s.atP p).ιE t + (((k : Fin 3) : ℕ) : (D.s.atP p).Ep) =
          (D.s.atP p).ιE (t + (((k : Fin 3) : ℕ) : D.host.E)) := by rw [map_add, map_natCast]
      rw [he] at hku ⊢
      have hne : t + (((k : Fin 3) : ℕ) : D.host.E) ≠ 0 := by
        intro h0'
        rw [h0', map_zero] at hku
        exact not_isUnit_zero hku
      obtain ⟨hk1, hk2⟩ := hNp (t, s) hb k hne
      exact ⟨hk1, _, hk2, by rw [← map_mul, mul_inv_cancel₀ hne, map_one]⟩
    · simp only [blkTop, if_neg hsp, hbM]
      refine ⟨Subring.mul_mem _ (Subring.pow_mem _ hw1O _) h0.1, w0 ^ nu D.R.rS a' (a' + s - 1) *
        (D.s.atP p).ιE t⁻¹, Subring.mul_mem _ (Subring.pow_mem _ hw0O _) h0.2, ?_⟩
      calc w1 ^ nu D.R.rS a' (a' + s - 1) * (D.s.atP p).ιE t *
            (w0 ^ nu D.R.rS a' (a' + s - 1) * (D.s.atP p).ιE t⁻¹)
          = (w0 * w1) ^ nu D.R.rS a' (a' + s - 1) * ((D.s.atP p).ιE t * (D.s.atP p).ιE t⁻¹) := by ring
        _ = 1 := by rw [hw01, htt, one_pow, one_mul]
  obtain ⟨l, hl, hls, hlu⟩ := modBlocks_some (D.s.atP p).O (blkTop δ T T' p) w.1 1
    (fun b hb => (w.2.1 b hb).2) hunit
  have hsum : (l.map (fun b => (b.2 : ℕ))).sum = n := by rw [hls]; exact w.2.2
  refine ⟨⟨l, hsum⟩, ?_, ?_⟩
  · simp only [modPt, hl, dif_pos hsum]
  · apply inGLR_of_units
    intro b hb
    rw [hR]
    exact hlu b hb
end Formalism.L2.SG.Pf.LocModel
