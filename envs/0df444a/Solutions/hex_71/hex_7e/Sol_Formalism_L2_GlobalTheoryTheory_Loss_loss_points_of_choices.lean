-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.loss_points_of_choices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:35.01975+00:00
-- url     : https://prove2.me/submissions/63d48057-baf2-4e27-8c3c-5c0dec83853d

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_bd.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_T_not_inert
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Ga_at
import Theorems.hex_5d.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_Loss_IO_at
import Theorems.hex_2d.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_Loss_ASK_at
import Theorems.hex_6b.hex_f3.Thm_Formalism_L2_GlobalTheoryTheory_Loss_PsAt_eq
import Theorems.hex_98.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_Loss_sAt_eq
import Theorems.hex_22.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_Loss_large_order_primes_eq_filter
import Theorems.hex_be.hex_e6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_lifts_eq
import Theorems.hex_00.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Sig_eq
import Theorems.hex_c0.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_Loss_badAt_iff
import Theorems.hex_7f.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_Loss_parTie
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_bad_card
import Theorems.hex_15.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_Loss_second_spec
import Theorems.hex_5e.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_Loss_unserved_bad
import Theorems.hex_d7.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_firstHyp_at
import Theorems.hex_b8.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_Loss_side_at
import Theorems.hex_ec.hex_5c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_windows_ev
import Theorems.hex_0f.hex_12.Thm_Formalism_L2_GlobalTheoryTheory_Loss_mean_SigO
import Theorems.hex_ae.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_Loss_lossHyp_at
import Theorems.hex_05.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_Loss_mem_PsAt
import Theorems.hex_b0.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_Loss_two_not_inert
import Theorems.hex_b7.hex_f1.Thm_Formalism_L2_GlobalTheoryTheory_Loss_mem_sAt
import Theorems.hex_65.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_Loss_chBad_mono
import Theorems.hex_4c.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_Loss_ptH
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_0d.hex_5a.Thm_Formalism_MainNotions_LinkB_large_order_primes_eq_filter
import Theorems.hex_6e.hex_da.Thm_Formalism_MainNotions_Lnk_Sig_nonneg
import Theorems.hex_7b.hex_fa.Thm_Formalism_MainNotions_Lnk_askIsF
import Theorems.hex_57.hex_85.Thm_Formalism_MainNotions_Lnk_ioP_le
import Theorems.hex_52.hex_ea.Thm_Formalism_MainNotions_Lnk_one_le_n
import Theorems.hex_96.hex_2a.Thm_Formalism_MainNotions_Lnk_sc_eq
import Theorems.hex_8c.hex_05.Thm_Formalism_MainNotions_Lnk_tops_clause
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (Cb : ℝ) (hTT : ChosenTT Fm) (hBad : ChosenBad Fm Cb) (hG : LinkG Fm) : Lnk.StatementsAtPointsLargeScales Fm := by
  classical
  intro Cord hCord
  obtain ⟨xT, hTT⟩ := hTT
  obtain ⟨xB, hBad⟩ := hBad
  obtain ⟨C, xG, δ, hδ, hG⟩ := hG
  obtain ⟨xA, hAsk⟩ := Lnk.askIsF Fm
  obtain ⟨e, K, x0, hW⟩ := windows_ev Fm C Cb Cord hCord δ hδ
  refine ⟨e, K, max (max x0 xT) (max xB (max xG xA)), fun x hxx hwin => ?_⟩
  have e0 : x ≥ x0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxx
  have eT : x ≥ xT := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxx
  have eB : x ≥ xB := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxx
  have eG : x ≥ xG := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxx
  have eA : x ≥ xA := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hxx
  obtain ⟨hx, h3, hW⟩ := hW x e0
  obtain ⟨i0⟩ := Fm.Ix_win x hwin
  obtain ⟨hW, hp0⟩ := hW i0
  set bo : ℝ := (Fm.L x i0).sc.b ^ δ x with hbo
  have hbo0 : 0 ≤ bo := Real.rpow_nonneg (Real.exp_pos _).le _
  set P : Par := par Fm x i0 C bo Cb Cord with hP
  have hGi : ∀ i : Fm.Ix x, LinkG_at (Fm.Gx x i) Fm.GK C bo := fun i => by
    have := hG x eG i
    rwa [Lnk.sc_eq Fm hx i i0] at this
  have hH : ∀ i : Fm.Ix x, PtH (Fm.Gx x i) Fm.GK Fm.Cr := fun i => ptH Fm hx h3 i
  have hLa : ∀ i : Fm.Ix x, 0 ≤ (Fm.L x i).LaG := fun i => by
    have h1 := (Fm.sizes x hx i).2.2.2.2.2.2.2.2.1.1
    exact le_trans (Real.rpow_nonneg (lt_trans one_pos (Fm.L x i).sc.one_lt_alt).le _) h1
  have hp0i : ∀ i : Fm.Ix x, (Fm.L x i).sc.p0 (Fm.D x i).R.k ≤ (Fm.L x i).sc.X' := fun i => by
    rw [Lnk.sc_eq Fm hx i i0, Fm.R_eq x i i0]; exact hp0
  have hside := fun i : Fm.Ix x => side_at (Fm.Gx x i) Fm.GK Fm.Cr C bo (hH i) P (parTie hx i C bo Cb Cord) hbo0 (hLa i) (hp0i i)
  obtain ⟨-, -, -, -, -, -, -, ea0, eX0, eθ0⟩ := hside i0
  have hρ0 : 0 ≤ G.rhoB (Fm.D x i0) Fm.GK (Fm.L x i0).sc := hW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hXp : 0 < (Fm.L x i0).sc.X' := Real.exp_pos _
  have hJ : (SizeData₂.lifts (Fm.D x i0)).card = (Fm.D x i0).R.m := by
    unfold SizeData₂.lifts; rw [Nat.card_Icc]; omega
  have hTc : ∀ i : Fm.Ix x, (Fm.TTn x).card = (Fm.D x i).host.TT.card := fun i => by
    rw [← Fm.TT_eq x i, Finset.card_image_of_injective _ (Formalism.HC.Frame.A.val_injective _)]
  refine ⟨i0, P, ℕ, ℕ, ℕ, PsAt (Fm.L x i0), sAt (Fm.L x i0) Fm.GK, largeOrderResiduePrimes (Fm.L x i0), SizeData₂.lifts (Fm.D x i0), Fm.TTn x,
    badAt (Fm.Gx x i0), SigO, fun i p => G.ioP (Fm.Gx x i) Fm.GK (G.aL (Fm.L x i)) (G.bL (Fm.L x i)) p,
    fun i => ldAt (Fm.Gx x i) Fm.GK C bo, ⟨Fm.L_x x i0 hx, Fm.L_eps x i0, rfl, hW⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [← Finset.card_pos, hTc i0]
    have h1 := (hTT x eT i0).1
    have hx0 : 0 < (Fm.L x i0).sc.x := lt_trans one_pos (Fm.L x i0).sc.one_lt_alt
    have h2 : 0 < (Fm.L x i0).sc.delta1 * (Fm.D x i0).R.n / 2 := by
      have : 0 < (Fm.L x i0).sc.delta1 := Real.rpow_pos_of_pos hx0 _
      have h4 : (0 : ℝ) < (Fm.D x i0).R.n := lt_of_lt_of_le one_pos (Lnk.one_le_n _)
      positivity
    exact_mod_cast lt_of_lt_of_le h2 h1
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_PsAt hp
    exact ⟨h1, fun h => two_not_inert _ (h ▸ h2)⟩
  · intro p hp
    have hc := (mem_sAt Fm.GK).mp hp
    refine ⟨hc.1, le_trans hc.2.1.le ?_⟩
    show (Fm.L x i0).sc.X' ≤ (Fm.L x i0).sc.X' * (1 + Fm.Cr * G.rhoB (Fm.D x i0) Fm.GK (Fm.L x i0).sc)
    have : 0 ≤ Fm.Cr * G.rhoB (Fm.D x i0) Fm.GK (Fm.L x i0).sc :=
      mul_nonneg (le_trans zero_le_one Fm.one_le_Cr) hρ0
    nlinarith
  · intro p _ o
    exact Lnk.Sig_nonneg (Fm.Gx x i0) Fm.GK Fm.GK_nonneg (Fm.ex x hx i0).kapI_def _ _ p
  · intro p hp
    exact mean_SigO hx (hGi i0).2.2.2.2 p ((mem_sAt Fm.GK).mp hp)
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    rw [eX0]
    exact ⟨h2.1, (Nat.lt_ceil.mp (Finset.mem_range.mp h1)).le⟩
  · have h := Lnk.tops_clause (Fm.Gx x i0) (max Cb 0) ((Fm.D x i0).R.m : ℝ) (le_max_right _ _) (Nat.cast_nonneg _)
      (hTT x eT i0) (chBad_mono _ (hBad x eB i0))
    rw [hJ, ea0, hTc i0]
    simp only [bad_card]
    exact h
  · intro o i hcar
    have eP := PsAt_eq (i0 := i0) hx i
    have eS := sAt_eq (i0 := i0) hx i
    have eL := lifts_eq (i0 := i0) i
    have eC := large_order_primes_eq_filter (i0 := i0) hx i
    have eR := Fm.R_eq x i i0
    have tie := parTie (i0 := i0) hx i C bo Cb Cord
    obtain ⟨-, -, -, -, -, -, -, ea, eX, eθ⟩ := hside i
    have em : (Fm.D x i).R.m = (Fm.D x i0).R.m := congrArg Ranks.m eR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hTc i, ?_, ?_, ?_⟩
    · intro p _
      have h := Lnk.ioP_le (Fm.Gx x i) Fm.GK p ((hGi i).2.1 p)
        (Lnk.Sig_nonneg (Fm.Gx x i) Fm.GK Fm.GK_nonneg (Fm.ex x hx i).kapI_def _ _ p)
      rw [Sig_eq hx i o hcar p] at h
      rw [hJ, hTc i, ea, ← em]
      exact h
    · have h := lossHyp_at (Fm.Gx x i) Fm.GK Fm.Cr C bo (hH i) (hGi i) P tie hbo0 (hLa i) (hp0i i)
      rw [eP, eL] at h
      have e2 : TTv (Fm.D x i) = Fm.TTn x := Fm.TT_eq x i
      rwa [e2] at h
    · have h := firstHyp_at (Fm.Gx x i) Fm.GK Fm.Cr C bo (hH i) (T_not_inert _) P tie
      rwa [eP] at h
    · intro p _ h
      obtain ⟨h1, h2⟩ := second_spec (Fm.Gx x i) Fm.GK p h
      rw [← eS, eθ, ← Sig_eq hx i o hcar p]
      exact ⟨(mem_sAt Fm.GK).mpr h1, h2⟩
    · intro p hp h n hn
      rw [← eP] at hp
      have e2 : Fm.TTn x = TTv (Fm.D x i) := (Fm.TT_eq x i).symm
      rw [e2] at hn
      have hn' : n ∈ TTv (Fm.D x i) ∧ n ∉ (ldAt (Fm.Gx x i) Fm.GK C bo).TTp p := by
        simpa only [Finset.mem_sdiff] using hn
      obtain ⟨hn1, hn2⟩ := hn'
      obtain ⟨h1, h2⟩ := unserved_bad (Fm.Gx x i) Fm.GK Fm.Cr C bo (hH i) (T_not_inert _) p hp h n (Finset.mem_sdiff.mpr ⟨hn1, hn2⟩)
      rw [← eC]
      exact ⟨h1, (badAt_iff hx i p n).mp h2⟩
    · rw [hJ, em]
    · rw [← eL]; exact Ga_at (Fm.Gx x i) Fm.GK Fm.Cr C bo (hH i)
    · rw [← eS]; exact IO_at (Fm.Gx x i) Fm.GK Fm.Cr (hH i)
    · have h := ASK_at (Fm.Gx x i) Fm.GK Fm.Cr C bo (hH i)
      have e2 : TTv (Fm.D x i) = Fm.TTn x := Fm.TT_eq x i
      rw [eP, eL, e2, ← tie.d] at h
      rw [h]
      exact hAsk x eA i
end Formalism.L2.GlobalTheoryTheory.Loss
