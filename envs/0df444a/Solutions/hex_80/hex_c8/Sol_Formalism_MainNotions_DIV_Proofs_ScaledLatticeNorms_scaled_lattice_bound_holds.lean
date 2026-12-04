-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scaled_lattice_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:00:16.825167+00:00
-- url     : https://prove2.me/submissions/3847b79e-2733-425e-9d27-58eaa81d96b4

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_f2.hex_82.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_ne_bot_of_rkK_pos
import Theorems.hex_71.hex_1a.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_fg_of_le_fg
import Theorems.hex_a1.hex_38.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_mu_le_muMax
import Theorems.hex_a2.hex_f2.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_muMax_mono
import Theorems.hex_09.hex_1d.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_map_ne_bot
import Theorems.hex_d0.hex_f0.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_map_le_cutE
import Theorems.hex_99.hex_52.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_level
import Theorems.hex_f2.hex_2f.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_span_top
import Theorems.hex_0e.hex_e9.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_span_cut
import Theorems.hex_19.hex_cb.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_muDual_eq
import Theorems.hex_d5.hex_dc.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_cut_mul_one
import Theorems.hex_3f.hex_74.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_cut_mul_le
import Theorems.hex_ee.hex_1b.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_key_ineq
import Theorems.hex_cb.hex_8b.Thm_Formalism_F_muMax_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_83.hex_0f.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_ne_bot_of_rkK_pos
import Theorems.hex_b4.hex_32.Thm_Formalism_MainNotions_PrimeDegreeVariant_card_tie
import Theorems.hex_30.hex_fe.Thm_Formalism_MainNotions_PrimeDegreeVariant_nbar_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_4c.Thm_PI_Dv_Tr_span_cut
import Theorems.hex_c3.hex_f7.Thm_PI_WGB_mStarA_cc
import Theorems.hex_90.hex_0c.Thm_PI_WGB_mStarA_cl
import Theorems.hex_14.hex_30.Thm_PI_WGB_mStarA_lc
import Theorems.hex_25.hex_95.Thm_PI_WGB_mStarA_ll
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
attribute [local simp] PI.WGB.mStarA_cc
attribute [local simp] PI.WGB.mStarA_cl
attribute [local simp] PI.WGB.mStarA_lc
attribute [local simp] PI.WGB.mStarA_ll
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.finiteLevelGroupFintype
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (Y : Prov D X) (C : ℝ) : GGFromIrreducibility Y C := by
  intro h0 h51 hTT h3 h4
  unfold Conclusion5 Formalism.BasicNotions.LemmaT
  intro hδ HH0 hH
  have hfrg : frg D = (D.R.f : ℝ) * D.R.r / (min (D.host.g 0) (D.host.g 1) : ℕ) := rfl
  rw [← hfrg] at hδ ⊢
  obtain ⟨hGL, -, heG, hL0, hLs⟩ := h51
  obtain ⟨lab, hlab, hgood⟩ := hTT
  have hAX : ∀ v, IsUnit (Y.RK.X v).det := hGL.1.1
  have hAL : Y.RK.L.FG := hGL.1.2.1
  have hM1 : M1 Y.T Y.P0 := fun s => (h3 lab hlab s (hgood s)).1
  have hM1' : ∀ s, nS Y.T Y.P0 s = 1 := hM1
  have hNs : ∀ s, |(nS Y.T Y.Ps s : ℝ) - nbar D| ≤ C * frg D * nbar D :=
    fun s => (h3 lab hlab s (hgood s)).2
  obtain ⟨hrkS, hdegS, hmaxS⟩ := h4 D.what₂.LL (G0g D.nd) Y.T Y.P0 Y.Ps hM1 Y.RK Y.rho hGL
  obtain ⟨hrk0, hdeg0, -⟩ := h4 D.what₂.LL (G0g D.nd) Y.T Y.P0 Y.P0 hM1 Y.RK Y.rho hGL
  simp only [cut_mul_one Y.RK Y.rho _ _ heG] at hrkS hdegS hmaxS hrk0 hdeg0

  have hcard1 : (1 : ℝ) ≤ Fintype.card (G0g D.nd) := by exact_mod_cast Fintype.card_pos
  have hlam : laG (G0g D.nd) = lam0 D := by unfold laG Formalism.BasicNotions.lam0; rw [card_tie]
  have hlam0 : 0 ≤ lam0 D := by rw [← hlam]; exact Real.log_nonneg hcard1
  have hlogn : ∀ n : ℕ, n ∣ Fintype.card (G0g D.nd) → Real.log n ≤ lam0 D ∧ n ≠ 0 := by
    intro n hd
    have hn : 0 < n := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
    refine ⟨?_, hn.ne'⟩
    rw [← hlam]; unfold laG
    exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_of_dvd Fintype.card_pos hd)
  have hlogc : ∀ c : ℝ, 1 ≤ c → c ≤ Fintype.card (G0g D.nd) → Real.log c ≤ lam0 D ∧ 0 ≤ Real.log c := by
    intro c h1 h2
    exact ⟨by rw [← hlam]; exact Real.log_le_log (by linarith) h2, Real.log_nonneg h1⟩

  obtain ⟨hj0, hr0, hjL0, ⟨n0, hn0d, hn0⟩, ⟨c0, hc01, hc0c, hcn0⟩⟩ := hL0
  obtain ⟨hjs, hrs, hjLs, ⟨ns, hnsd, hns⟩, ⟨cs, hcs1, hcsc, hcns⟩⟩ := hLs
  obtain ⟨hln0, hn00⟩ := hlogn n0 hn0d
  obtain ⟨hlns, hns0⟩ := hlogn ns hnsd
  obtain ⟨hlc0, hlc00⟩ := hlogc c0 hc01 hc0c
  obtain ⟨hlcs, hlcs0⟩ := hlogc cs hcs1 hcsc
  have ec0 : cut Y.RK Y.rho (eps Y.P0) Y.RK.L = cutE Y.RK (Y.rho.asAlgebraHom (eps Y.P0)) Y.RK.L := rfl
  have ecs : cut Y.RK Y.rho (eps Y.Ps) Y.RK.L = cutE Y.RK (Y.rho.asAlgebraHom (eps Y.Ps)) Y.RK.L := rfl
  have hR0 : X.principalHermitianLattice.L ≠ ⊥ := ne_bot_of_rkK_pos h0
  have hcut0 : cutE Y.RK (Y.rho.asAlgebraHom (eps Y.P0)) Y.RK.L ≠ ⊥ := by
    intro hb
    exact map_ne_bot Y.j0 hj0 hR0 (eq_bot_iff.2 (hb ▸ map_le_cutE Y.RK X.principalHermitianLattice _ Y.j0 hr0 hjL0))
  obtain ⟨hF0, hne0, hrkeq0, a1, a2, a3, a4⟩ :=
    level Y.RK X.principalHermitianLattice hAX hAL X.s.RR_frames _ Y.j0 hj0 hr0 hjL0 n0 hn00 hn0 c0 hc01 hcn0 hcut0

  have hrk0' : rkL Y.RK (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) = ∑ s, rS Y.T Y.P0 Y.RK Y.rho s := by
    rw [hrk0]; unfold rkT; simp only [hM1', one_mul]
  have hRn : 0 < ∑ s, rS Y.T Y.P0 Y.RK Y.rho s := by
    rw [← hrk0']; show 0 < Formalism.HN.rkK _; rw [ec0, ← hrkeq0]; exact h0
  have hR : (0 : ℝ) < ∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ) := by exact_mod_cast hRn
  obtain ⟨s0, -, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRn.ne'
  have hnb := nbar_pos D
  have hδ0 : 0 ≤ C * frg D := by
    by_contra hneg
    push Not at hneg
    have := hNs s0
    have : C * frg D * nbar D < 0 := mul_neg_of_neg_of_pos hneg hnb
    linarith [abs_nonneg ((nS Y.T Y.Ps s0 : ℝ) - nbar D)]
  have hNpos : ∀ s, 0 < nS Y.T Y.Ps s := by
    intro s
    have h1 := (abs_le.1 (hNs s)).1
    have : (0 : ℝ) < nS Y.T Y.Ps s := by nlinarith
    exact_mod_cast this
  have hrkSpos : 0 < rkT Y.T Y.P0 Y.Ps Y.RK Y.rho := by
    unfold rkT
    exact lt_of_lt_of_le (Nat.mul_pos (hNpos s0) (Nat.pos_of_ne_zero hs0))
      (Finset.single_le_sum (f := fun s => nS Y.T Y.Ps s * rS Y.T Y.P0 Y.RK Y.rho s)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s0))
  have hcuts : cutE Y.RK (Y.rho.asAlgebraHom (eps Y.Ps)) Y.RK.L ≠ ⊥ :=
    ne_bot_of_rkK_pos (by rw [← ecs]; show 0 < rkL _ _; rw [hrkS]; exact hrkSpos)
  obtain ⟨hFs, hnes, hrkeqs, b1, b2, b3, b4⟩ :=
    level Y.RK D.div.RR hAX hAL D.div_good.1 _ Y.js hjs hrs hjLs ns hns0 hns cs hcs1 hcns hcuts

  have hS0 := span_top Y.RK X.principalHermitianLattice _ Y.j0 hj0 hr0 n0 hn00 hn0 (span_cut Y.RK Y.rho hGL Y.P0)
  have hSs := span_top Y.RK D.div.RR _ Y.js hjs hrs ns hns0 hns (span_cut Y.RK Y.rho hGL Y.Ps)
  have hD0 : X.principalHermitianLattice.muDual = - X.principalHermitianLattice.mu := muDual_eq X.principalHermitianLattice X.s.RR_frames hF0 hS0 hne0
  have hDs : D.div.RR.muDual = - D.div.RR.mu := muDual_eq D.div.RR D.div_good.1 hFs hSs hnes

  have hFG0 : (cut Y.RK Y.rho (eps Y.P0) Y.RK.L).FG := fg_of_le_fg hAL inf_le_left
  have hd : ∀ s, degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L) ≤
      (rS Y.T Y.P0 Y.RK Y.rho s : ℝ) * Formalism.HN.muMaxDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) := by
    intro s
    show (Formalism.HN.rkK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L) : ℝ) *
        Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L) ≤
      (Formalism.HN.rkK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L) : ℝ) *
        Formalism.HN.muMaxDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L)
    by_cases hs : Formalism.HN.rkK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L) = 0
    · rw [hs]; simp
    · have hle := cut_mul_le Y.RK Y.rho (eps Y.P0) (eS Y.T s) Y.RK.L
      have hFGs := fg_of_le_fg hFG0 hle
      have hne := ne_bot_of_rkK_pos (Nat.pos_of_ne_zero hs)
      exact mul_le_mul_of_nonneg_left ((mu_le_muMax Y.RK.b Y.RK.X hAX _ hFGs hne).trans
        (muMax_mono Y.RK.b Y.RK.X hAX hle hFGs hFG0 hne)) (Nat.cast_nonneg _)

  have hrkr : ((rkT Y.T Y.P0 Y.Ps Y.RK Y.rho : ℕ) : ℝ) =
      ∑ s, (nS Y.T Y.Ps s : ℝ) * (rS Y.T Y.P0 Y.RK Y.rho s : ℝ) := by
    unfold rkT; push_cast; rfl
  have hrkrpos : (0 : ℝ) < ∑ s, (nS Y.T Y.Ps s : ℝ) * (rS Y.T Y.P0 Y.RK Y.rho s : ℝ) := by
    rw [← hrkr]; exact_mod_cast hrkSpos
  have hmuS : -(Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.Ps) Y.RK.L)) ≤
      -(∑ s, (nS Y.T Y.Ps s : ℝ) * degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) /
        (∑ s, (nS Y.T Y.Ps s : ℝ) * (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) + 10 * lam0 D := by
    have h1 := (abs_le.1 hdegS).1
    rw [hlam, hrkr] at h1
    have h2 : degL Y.RK (cut Y.RK Y.rho (eps Y.Ps) Y.RK.L) =
        (∑ s, (nS Y.T Y.Ps s : ℝ) * (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) *
          Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.Ps) Y.RK.L) := by
      rw [← hrkr, ← hrkS]; rfl
    have h3 : (∑ s, (nS Y.T Y.Ps s : ℝ) * degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) /
        (∑ s, (nS Y.T Y.Ps s : ℝ) * (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) ≤
        Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.Ps) Y.RK.L) + 10 * lam0 D := by
      rw [div_le_iff₀ hrkrpos]; nlinarith
    rw [neg_div]; linarith

  have hmu0 : -(∑ s, degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) /
      (∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) ≤
      -(Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L)) + 10 * lam0 D := by
    have h1 := (abs_le.1 hdeg0).2
    simp only [hM1', Nat.cast_one, one_mul] at h1
    have hr : ((rkT Y.T Y.P0 Y.P0 Y.RK Y.rho : ℕ) : ℝ) = ∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ) := by
      unfold rkT; simp only [hM1', one_mul]; push_cast; rfl
    rw [hlam, hr] at h1
    have h2 : degL Y.RK (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) =
        (∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) * Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) := by
      rw [← hr, ← hrk0]; rfl
    have h3 : Formalism.HN.muDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) - 10 * lam0 D ≤
        (∑ s, degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) / (∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) := by
      rw [le_div_iff₀ hR]; nlinarith
    rw [neg_div]; linarith
  have key : -(∑ s, (nS Y.T Y.Ps s : ℝ) * degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) /
      (∑ s, (nS Y.T Y.Ps s : ℝ) * (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) ≤
      -(∑ s, degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) / (∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) +
      3 * (C * frg D) * (-(∑ s, degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) /
        (∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) +
        Formalism.HN.muMaxDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L)) :=
    key_ineq (fun s => (nS Y.T Y.Ps s : ℝ)) (fun s => (rS Y.T Y.P0 Y.RK Y.rho s : ℝ))
      (fun s => degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) (nbar D) (C * frg D) _ hnb hδ0 hδ
      hNs (fun s => Nat.cast_nonneg _) hd hR
  have hmx := hmaxS hrkSpos
  change Formalism.HN.muMaxDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.Ps) Y.RK.L) ≤
    Formalism.HN.muMaxDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) + 10 * laG (G0g D.nd) at hmx
  rw [hlam] at hmx
  rw [← ec0] at a1 a2 a3 a4
  rw [← ecs] at b1 b2 b3 b4
  refine ⟨by linarith, ?_⟩
  have hxM : -(∑ s, degL Y.RK (cut Y.RK Y.rho (eps Y.P0 * eS Y.T s) Y.RK.L)) /
        (∑ s, (rS Y.T Y.P0 Y.RK Y.rho s : ℝ)) +
        Formalism.HN.muMaxDef Y.RK.b Y.RK.X (cut Y.RK Y.rho (eps Y.P0) Y.RK.L) ≤
      X.principalHermitianLattice.muDual + HH0 + 13 * lam0 D := by linarith
  have h3δ : (0 : ℝ) ≤ 3 * (C * frg D) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hxM h3δ
  have hdl : 0 ≤ C * frg D * lam0 D := mul_nonneg hδ0 hlam0
  linarith
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
