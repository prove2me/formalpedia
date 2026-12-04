-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Conj.conj_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:23.726602+00:00
-- url     : https://prove2.me/submissions/fc8b70a0-8d5d-4547-87f5-25c8232ab04e

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_dc.hex_6b.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_hJ_add
import Theorems.hex_ea.hex_9a.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_hJ_span_zero
import Theorems.hex_2d.hex_17.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_spanLt_mono
import Theorems.hex_c6.hex_57.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_mem_spanLt
import Theorems.hex_74.hex_76.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_sub_mem_of
import Theorems.hex_5a.hex_48.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_maps_of
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open Matrix Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
variable {n r : ℕ} (ε : Fin n → Bool)
variable (gg : ℕ) (E F : Fin r → Fin n → ℂ) (Z Z' : Fin n → ℂ) (g gi : Matrix (Fin n) (Fin n) ℂ)
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
theorem _root_.solution (hgi : gi * g = 1) (hgi' : g * gi = 1)
    (hiso : ∀ x y, hJ ε (g *ᵥ x) (g *ᵥ y) = hJ ε x y)
    (hEg : ∀ b : Fin r, g *ᵥ E b - E b ∈ spanLt E b.1) (hEgi : ∀ b : Fin r, gi *ᵥ E b - E b ∈ spanLt E b.1)
    (hZ : g *ᵥ Z' - Z ∈ spanLt E r)
    (hFE : ∀ a b, hJ ε (F a) (E b) = if a = b then 1 else 0)
    (hFZ : ∀ a, hJ ε (F a) Z = 0) (hFZ' : ∀ a, hJ ε (F a) Z' = 0)
    (s : Matrix (Fin n) (Fin n) ℂ) :
    (InS E Z s → InS E Z' (gi * s * g) ∧ psiR ε gg E F Z' (gi * s * g) = psiR ε gg E F Z s) ∧
    (InN ε E Z s → InN ε E Z' (gi * s * g)) := by
  have hc : ∀ v, (gi * s * g - 1) *ᵥ v = gi *ᵥ (s *ᵥ (g *ᵥ v) - g *ᵥ v) := by
    intro v
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec v gi g, hgi, Matrix.one_mulVec]
  have hgiX : ∀ a, ∀ w ∈ spanLt E a, gi *ᵥ w ∈ spanLt E a := maps_of E gi hEgi

  have hiso' : ∀ x w, hJ ε (g *ᵥ x) w = hJ ε x (gi *ᵥ w) := by
    intro x w
    have := hiso x (gi *ᵥ w)
    rwa [Matrix.mulVec_mulVec, hgi', Matrix.one_mulVec] at this

  have hFlow : ∀ (a : Fin r) (w : Fin n → ℂ), w ∈ spanLt E a.1 → hJ ε (F a) w = 0 := by
    intro a w hw
    refine hJ_span_zero ε (F a) _ ?_ w hw
    rintro _ ⟨b, hb, rfl⟩
    rw [hFE, if_neg]
    intro h; subst h; simp at hb

  have hgF : ∀ (a : Fin r) (w : Fin n → ℂ), w ∈ spanLt E (a.1 + 1) → hJ ε (g *ᵥ F a) w = hJ ε (F a) w := by
    intro a w hw
    rw [hiso', show gi *ᵥ w = w + (gi *ᵥ w - w) by abel, hJ_add, hFlow a _ (sub_mem_of E gi hEgi a.1 w hw),
      add_zero]
  constructor
  · intro hs
    obtain ⟨hsE, hsZ⟩ := hs
    have hsX : ∀ a, ∀ w ∈ spanLt E (a + 1), s *ᵥ w - w ∈ spanLt E a := by
      intro a w hw
      exact sub_mem_of E s (fun b => by
        have := hsE b
        rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at this) a w hw
    have hsE' : ∀ b : Fin r, s *ᵥ E b - E b ∈ spanLt E b.1 := fun b => by
      have := hsE b
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at this
    have hsXX : ∀ a, ∀ w ∈ spanLt E a, s *ᵥ w ∈ spanLt E a := maps_of E s hsE'
    have hsZ' : s *ᵥ Z - Z ∈ spanLt E r := by rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at hsZ
    refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
    · rw [hc]
      refine hgiX _ _ ?_
      have h1 : g *ᵥ E a = E a + (g *ᵥ E a - E a) := by abel
      rw [h1, Matrix.mulVec_add, show s *ᵥ E a + s *ᵥ (g *ᵥ E a - E a) - (E a + (g *ᵥ E a - E a)) =
        (s *ᵥ E a - E a) + (s *ᵥ (g *ᵥ E a - E a) - (g *ᵥ E a - E a)) by abel]
      exact Submodule.add_mem _ (hsE' a) (by
        have := hsXX _ _ (hEg a)
        exact Submodule.sub_mem _ this (hEg a))
    · rw [hc]
      refine hgiX _ _ ?_
      have h1 : g *ᵥ Z' = Z + (g *ᵥ Z' - Z) := by abel
      rw [h1, Matrix.mulVec_add, show s *ᵥ Z + s *ᵥ (g *ᵥ Z' - Z) - (Z + (g *ᵥ Z' - Z)) =
        (s *ᵥ Z - Z) + (s *ᵥ (g *ᵥ Z' - Z) - (g *ᵥ Z' - Z)) by abel]
      exact Submodule.add_mem _ hsZ' (Submodule.sub_mem _ (hsXX _ _ hZ) hZ)
    ·
      have hroot : ∀ a, rootCoord ε E F Z' (gi * s * g) a = rootCoord ε E F Z s a := by
        intro a
        unfold rootCoord

        set N := nxt E Z a with hN
        set N' := nxt E Z' a with hN'
        have hxa : g *ᵥ N' - N ∈ spanLt E (a.1 + 1) := by
          by_cases h : a.1 + 1 < r
          · simp only [hN, hN', nxt, dif_pos h]
            exact hEg ⟨a.1 + 1, h⟩
          · simp only [hN, hN', nxt, dif_neg h]
            have : a.1 + 1 = r := by omega
            rw [this]; exact hZ
        have hsN : s *ᵥ N - N ∈ spanLt E (a.1 + 1) := by
          by_cases h : a.1 + 1 < r
          · simp only [hN, nxt, dif_pos h]
            exact hsE' ⟨a.1 + 1, h⟩
          · simp only [hN, nxt, dif_neg h]
            have : a.1 + 1 = r := by omega
            rw [this]; exact hsZ'
        have hFN : hJ ε (F a) N' = hJ ε (F a) N := by
          by_cases h : a.1 + 1 < r
          · simp only [hN, hN', nxt, dif_pos h]
          · simp only [hN, hN', nxt, dif_neg h]
            rw [hFZ, hFZ']
        have e1 : (gi * s * g) *ᵥ N' = gi *ᵥ (s *ᵥ (g *ᵥ N')) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [e1]
        have e2 : hJ ε (F a) (gi *ᵥ (s *ᵥ (g *ᵥ N'))) = hJ ε (g *ᵥ F a) (s *ᵥ (g *ᵥ N')) := (hiso' _ _).symm
        rw [e2]
        set x := g *ᵥ N' - N with hx
        have hgN : g *ᵥ N' = N + x := by rw [hx]; abel
        rw [hgN, Matrix.mulVec_add]
        have hdec : s *ᵥ N + s *ᵥ x = (N + x) + ((s *ᵥ N - N) + (s *ᵥ x - x)) := by abel
        have hbase : hJ ε (g *ᵥ F a) (N + x) = hJ ε (F a) N := by
          rw [← hgN, hiso, hFN]
        rw [hdec, hJ_add ε _ (N + x), hJ_add ε _ (s *ᵥ N - N), hbase, hgF a _ hsN,
          hgF a _ (spanLt_mono E (Nat.le_succ _) (hsX a.1 x hxa)), hFlow a _ (hsX a.1 x hxa), add_zero, ← hJ_add]
        congr 1
        abel
      unfold psiR
      simp only [hroot]
  · intro hs
    obtain ⟨⟨hsE, hsZ⟩, hsN⟩ := hs
    have hsE' : ∀ b : Fin r, s *ᵥ E b - E b ∈ spanLt E b.1 := fun b => by
      have := hsE b
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at this
    have hsXX : ∀ a, ∀ w ∈ spanLt E a, s *ᵥ w ∈ spanLt E a := maps_of E s hsE'
    have hsZ' : s *ᵥ Z - Z ∈ spanLt E r := by rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at hsZ
    refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
    · rw [hc]
      refine hgiX _ _ ?_
      have h1 : g *ᵥ E a = E a + (g *ᵥ E a - E a) := by abel
      rw [h1, Matrix.mulVec_add, show s *ᵥ E a + s *ᵥ (g *ᵥ E a - E a) - (E a + (g *ᵥ E a - E a)) =
        (s *ᵥ E a - E a) + (s *ᵥ (g *ᵥ E a - E a) - (g *ᵥ E a - E a)) by abel]
      exact Submodule.add_mem _ (hsE' a) (Submodule.sub_mem _ (hsXX _ _ (hEg a)) (hEg a))
    · rw [hc]
      refine hgiX _ _ ?_
      have h1 : g *ᵥ Z' = Z + (g *ᵥ Z' - Z) := by abel
      rw [h1, Matrix.mulVec_add, show s *ᵥ Z + s *ᵥ (g *ᵥ Z' - Z) - (Z + (g *ᵥ Z' - Z)) =
        (s *ᵥ Z - Z) + (s *ᵥ (g *ᵥ Z' - Z) - (g *ᵥ Z' - Z)) by abel]
      exact Submodule.add_mem _ hsZ' (Submodule.sub_mem _ (hsXX _ _ hZ) hZ)
    · rw [hc]
      refine hgiX _ _ ?_
      have hgy : ∀ a, hJ ε (E a) (g *ᵥ y) = 0 := by
        intro a
        have e : E a = g *ᵥ (gi *ᵥ E a) := by rw [Matrix.mulVec_mulVec, hgi', Matrix.one_mulVec]
        rw [e, hiso]

        have hm : gi *ᵥ E a ∈ spanLt E r := hgiX r _ (mem_spanLt E a a.2)
        have hy' : ∀ w ∈ spanLt E r, hJ ε w y = 0 := by
          intro w hw
          induction hw using Submodule.span_induction with
          | mem x hx => obtain ⟨b, -, rfl⟩ := hx; exact hy b
          | zero => simp [hJ]
          | add x z _ _ hx hz => simp only [hJ, star_add, add_dotProduct] at hx hz ⊢; rw [hx, hz, add_zero]
          | smul c x _ hx => simp only [hJ, star_smul, smul_dotProduct] at hx ⊢; rw [hx, smul_zero]
        exact hy' _ hm
      have := hsN (g *ᵥ y) hgy
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec] at this
end Formalism.L2.SG.Pf.IdBlocks2.Conj
