-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.lattice_frames_exist_of_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:47:05.146716+00:00
-- url     : https://prove2.me/submissions/69156890-5f3b-47ac-a713-89e279db547e

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_e3.hex_6e.Thm_Formalism_IndefR_Seed_FrmC_frMat_det_ne
import Theorems.hex_c7.hex_14.Thm_Formalism_IndefR_Seed_FrmC_betaYOf_val
import Theorems.hex_2c.hex_43.Thm_Formalism_IndefR_Seed_FrmC_nfScal_one
import Theorems.hex_3f.hex_e2.Thm_Formalism_IndefR_Seed_FrmC_N_zero
import Theorems.hex_3c.hex_c6.Thm_Formalism_IndefR_Seed_FrmC_frame0_eq
import Theorems.hex_73.hex_57.Thm_Formalism_IndefR_Seed_FrmC_rank_Yc
import Theorems.hex_0e.hex_4b.Thm_Formalism_IndefR_Seed_FrmC_k_le_N
import Theorems.hex_8c.hex_48.Thm_Formalism_IndefR_Seed_FrmC_pz_ne
import Theorems.hex_08.hex_d7.Thm_Formalism_IndefR_Seed_FrmC_scAt_ne
import Theorems.hex_97.hex_8d.Thm_Formalism_IndefR_Seed_FrmC_scAt_off
import Theorems.hex_81.hex_99.Thm_Formalism_IndefR_Seed_FrmC_scJ_succ
import Theorems.hex_fe.hex_13.Thm_Formalism_IndefR_Seed_FrmC_unimod_Y
import Theorems.hex_f5.hex_7a.Thm_Formalism_IndefR_Seed_FrmC_colN_at
import Theorems.hex_e6.hex_f3.Thm_Formalism_IndefR_Seed_FrmC_xSpan_of
import Theorems.hex_75.hex_73.Thm_Formalism_BasicNotions_Ranks_N_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution {D : D7} {pz lam : D.host.E} (hF : DiagonalEntries D pz lam) {T : Type} (Pg Sd : Finset (Pl D.host.E))
    (Q : T → Finset (Pl D.host.E)) (hFP : FramePatch D) (hVP : VertexPatch D)
    (hSd : ∀ PP ∈ Sd, PP ∉ Pg → ((2 : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧ ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hQ : ∀ t, ∀ PP ∈ Q t, PP ∉ Pg → ((2 : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal ∧ ((D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal)
    (hPgN : ∀ PP ∈ Pg, ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal)
    (hPgc : ∀ PP ∈ Pg, ∀ PP', Lev.IsConjPl PP PP' → PP' ≠ PP → PP' ∉ Pg ∧ PP' ∉ Sd ∧ ∀ t, PP' ∉ Q t) :
    Seed.Frm.LatFramesExist Pg Sd Q (eD D) (evD D lam) (zD D pz) (fun _ _ => 1) (fun _ => 1) := by
  let S : Set (Pl D.host.E) := {PP | PP ∈ Pg ∨ PP ∈ Sd ∨ ∃ t, PP ∈ Q t}
  have hgpos : 0 < D.host.g 0 * D.host.g 1 := Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos
  have hY : ∀ j, ∃ (β : GL (Fin (Yc D j).rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin (Yc D j).rank → D.host.E)),
      j < D.R.m → IsSDFrame (Yc D j) β Λ (D.host.g 0 * D.host.g 1) ∧
        ∀ PP ∈ S, ∀ ei : AE D, Formalism.L2.NTheta.IsIdemAt ei PP → ∀ r c,
          toEAf D ei * β.val r c =
            toEAf D ei * eToEAf D (frMat _ D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scAt D Pg j PP) pz r c) := by
    intro j
    by_cases hj : j < D.R.m
    · have hU : ∀ PP ∈ S, PP ∉ Pg → UnimodAt PP (frMat (Yc D j).rank D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scJ D j) pz) := by
        intro PP hPP hB
        rcases hPP with h | h | ⟨t, h⟩
        · exact absurd h hB
        · obtain ⟨h2, hT⟩ := hSd PP h hB
          exact unimod_Y hF j hj PP hT
        · obtain ⟨h2, hT⟩ := hQ t PP h hB
          exact unimod_Y hF j hj PP hT
      have hC : ∀ PP ∈ Pg, ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal → ∀ PP', Lev.IsConjPl PP PP' →
          PP' ≠ PP → PP' ∉ S ∧ PP' ∉ Pg := by
        intro PP hPP _ PP' hc hne
        obtain ⟨a1, a2, a3⟩ := hPgc PP hPP PP' hc hne
        refine ⟨?_, a1⟩
        rintro (h | h | ⟨t, h⟩)
        · exact a1 h
        · exact a2 h
        · exact a3 t h
      obtain ⟨β, Λ, h1, h2⟩ := hFP (Yc D j) (hF.standard_lattice_Y _) _ hgpos S Pg
        (frMat _ D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scJ D j) pz)
        (fun PP => frMat _ D.R.k (D.R.N j) (D.R.m - 1 - j) lam (star lam) (scAt D Pg j PP) pz)
        hU (fun PP _ => frMat_det_ne _ _ _ _ _ _ _ _ (rank_Yc hF j hj) (k_le_N D j) hF.hlam
          (scAt_ne D Pg j PP) (pz_ne hF))
        (fun PP hPP hN => absurd (hPgN PP hPP) hN) hC
      refine ⟨β, Λ, fun _ => ⟨h1, fun PP hPP ei hei r c => ?_⟩⟩
      rw [h2 PP hPP ei hei r c]
      by_cases hB : PP ∈ Pg
      · rw [if_pos hB]
      · rw [if_neg hB, scAt_off D Pg j PP hB]
    · exact ⟨1, ⊥, fun h => absurd h hj⟩
  choose βY ΛY hβY using hY
  have hX := hFP D.sp.X' hF.standard_lattice_X 1 one_pos ∅ ∅ 1 (fun _ => 1) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨βX, ΛX, hX1, -⟩ := hX
  have hV : ∀ i : Fin D.R.m, ∃ (β : GL (Fin (Vc D i).rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin (Vc D i).rank → D.host.E)),
      IsSDFrame (Vc D i) β Λ 1 := fun i => by
    obtain ⟨β, Λ, h, -⟩ := hFP (Vc D i) (hF.standard_lattice_V _) 1 one_pos ∅ ∅ 1 (fun _ => 1) (by simp) (by simp) (by simp) (by simp)
    exact ⟨β, Λ, h⟩
  have hW : ∀ i : Fin D.R.m, ∃ (β : GL (Fin (Wc D i).rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin (Wc D i).rank → D.host.E)),
      IsSDFrame (Wc D i) β Λ 1 := fun i => by
    obtain ⟨β, Λ, h, -⟩ := hFP (Wc D i) (hF.standard_lattice_W _) 1 one_pos ∅ ∅ 1 (fun _ => 1) (by simp) (by simp) (by simp) (by simp)
    exact ⟨β, Λ, h⟩
  choose βV ΛV hβV using hV
  choose βW ΛW hβW using hW
  refine ⟨ΛY, ΛX, ΛV, ΛW, βY, βX, βV, βW, ⟨fun j hj => ((hβY j) hj).1, hX1, hβV, hβW⟩, fun t => ⟨?_, ?_⟩, ?_⟩
  ·
    intro PP hPP ei hei j hj1 hjm
    have hPS : PP ∈ S := by
      simp only [Finset.mem_union] at hPP
      rcases hPP with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨t, h⟩)
      · exact Or.inr (Or.inl h)
    have hcol := ((hβY j) hjm).2 PP hPS ei hei
    refine ⟨fun i hi col hcol' r => ?_, fun col hcol' => ?_⟩
    · rw [betaYOf_val βY j hjm.le, hcol]
      congr 2
      simp only [frMat, Matrix.of_apply, Fin.val_mk, hcol', colN_at (pz := pz) Pg j PP i hi, nfScal_one, one_mul]
      simp only [scAt, scJ_succ D j i hj1, mul_one]
      congr 1
      simp only [adaptedVector, adaptedVectorOnIndices, eD, evD, zD]
      split_ifs <;> rfl
    · refine xSpan_of hF j hjm (scAt D Pg j PP) _ ei col hcol' fun r => ?_
      rw [betaYOf_val βY j hjm.le, hcol]
      rfl
  ·
    have h0m : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
    intro PP hPP ei hei
    have hPS : PP ∈ S := by
      simp only [Finset.mem_union] at hPP
      rcases hPP with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨t, h⟩)
      · exact Or.inr (Or.inl h)
    have hcol := ((hβY 0) h0m).2 PP hPS ei hei
    refine ⟨fun i hi col hcol' r => ?_, fun col hcol' => ?_⟩
    · rw [betaYOf_val βY 0 (Nat.zero_le _), hcol]
      beta_reduce
      rw [frame0_eq hF i hi r]
      congr 2
      have hc' : (col : ℕ) = D.R.k + i := by rw [hcol', N_zero]
      simp only [frMat, Matrix.of_apply, Fin.val_mk, hc', colN_at (pz := pz) Pg 0 PP i (by omega), scAt]
      ring
    · refine xSpan_of hF 0 h0m (scAt D Pg 0 PP) _ ei col (Or.inl (by rw [← N_zero D]; exact hcol')) fun r => ?_
      rw [betaYOf_val βY 0 (Nat.zero_le _), hcol]
      rfl
  · intro i
    exact hVP ((i : ℕ) + 1) (by omega) (by omega) _ _ Pg (fun PP hPP PP' hc hne => (hPgc PP hPP PP' hc hne).1)
end Formalism.IndefR.Seed.FrmC
