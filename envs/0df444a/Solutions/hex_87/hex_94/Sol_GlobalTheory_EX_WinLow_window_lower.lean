-- Prove2me | solution 1 for GlobalTheory.EX.WinLow.window_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:50:17.195233+00:00
-- url     : https://prove2.me/submissions/ef19d3a0-312b-421f-862c-7aeccf1c61b2

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_c6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostBoundsTwoMulRpowLogSqLe
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DimVRowPos
import Definitions.hex_f7.hex_46.Def_Development_AutomorphicArithmetic_WeightCongruences_TorsionOrderLeTwoMulFinrankSq
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowLower
import Theorems.hex_eb.hex_d6.Thm_GlobalTheory_EX_WinLow_places_ok
import Theorems.hex_ba.hex_17.Thm_GlobalTheory_EX_WinLow_rank_consts
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_26.hex_df.Thm_Formalism_HermitianLattices_GenusMassVolumes_log_l_value_field_bound
import Theorems.hex_47.hex_d6.Thm_Formalism_HermitianLattices_GlobalBoundRefinements_log_l_value_field_bound
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_42.hex_31.Thm_Formalism_LogVandermondeBounds_vandermonde_place_lower_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_5c.Thm_Formalism_MainNotions_StandardLattice_cmField_unramified_massIdentity
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_f1.hex_ef.Thm_GlobalTheory_EX_WinLow_dimV_col
import Theorems.hex_cf.hex_b1.Thm_GlobalTheory_EX_WinLow_dimV_row
import Theorems.hex_cf.hex_ae.Thm_GlobalTheory_EX_WinLow_dimV_row_pos
import Theorems.hex_c2.hex_c7.Thm_GlobalTheory_EX_WinLow_fDeg_E
import Theorems.hex_f9.hex_d0.Thm_GlobalTheory_EX_WinLow_host_cm
import Theorems.hex_38.hex_36.Thm_GlobalTheory_EX_WinLow_idx_ratio
import Theorems.hex_07.hex_c8.Thm_GlobalTheory_EX_WinLow_mass_pos
import Theorems.hex_55.hex_aa.Thm_GlobalTheory_EX_WinLow_mass_tel
import Theorems.hex_cc.hex_3e.Thm_GlobalTheory_EX_WinLow_pi_le_v
import Theorems.hex_e2.hex_f3.Thm_GlobalTheory_EX_WinLow_prod_places
import Theorems.hex_c6.hex_16.Thm_GlobalTheory_EX_WinLow_scale_sizes
import Theorems.hex_bb.hex_09.Thm_GlobalTheory_EX_WinLow_vInv_E
import Theorems.hex_bd.hex_c7.Thm_GlobalTheory_EX_hostBounds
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
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset
namespace GlobalTheory.EX.WinLow
theorem _root_.solution : Formalism.MainNotions.StandardLattice.SiegelMassRatioCM → ∀ (eps : ℝ) (C : FC), 0 < eps → eps < 1 / 52 → Std C → ∀ cD : ℝ, 0 ≤ cD → ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ x0 : ℝ, ∀ (s : Scale) (P : PreCh) (q1 : ℕ) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool) (du : P.Word → ℕ) (Ds : ℝ), s.eps = eps → x0 ≤ s.x → ChOK s C cD ch P q1 a b c → (∀ u, (du u : ℝ) = (letI := P.H.cmStar; Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm P.H.E P.R.k) (Formalism.MainNotions.StandardLattice.stdLat P.H.E P.R.k)) * (Formalism.MainNotions.StandardLattice.idxColLoc (P.H.g 0) P.R.k ^ P.R.f * Formalism.MainNotions.StandardLattice.idxColLoc (P.H.g 1) P.R.k ^ P.R.f) * ∏ τ : Tau P.R, Formalism.MainNotions.StandardLattice.dimV (fun i : Fin P.R.k => (((P.hcW u τ).u i : ℚ) : ℝ))) → (2 / 3 : ℝ) ^ P.R.f * (letI := P.H.cmStar; Formalism.HermitianLatticesTheory.mass (Formalism.MainNotions.StandardLattice.stdForm P.H.E P.R.r) (Formalism.MainNotions.StandardLattice.stdLat P.H.E P.R.r)) * (Formalism.MainNotions.StandardLattice.idxRowLoc (P.H.g 0) P.R.k P.R.m ^ P.R.f * Formalism.MainNotions.StandardLattice.idxRowLoc (P.H.g 1) P.R.k P.R.m ^ P.R.f) * ∏ τ : Tau P.R, Formalism.MainNotions.StandardLattice.dimV (Fin.append (fun i => (((P.hcW P.u₀ τ).v i : ℚ) : ℝ)) (fun j => -(((P.hcW P.u₀ τ).b j : ℚ) : ℝ))) ≤ Ds → ∀ u, (P.R.m : ℝ) * s.L ≤ Real.log ((Ds / du u) ^ ((1 : ℝ) / (P.R.f * P.R.k)) * GamS C s P.R ^ (-(2 : ℝ) / (P.R.f * P.R.k))) := by
  intro h2b eps C h0 h1 hC cD hcD
  refine ⟨0, fun ch hch => ?_⟩
  obtain ⟨C1, hC1⟩ := Formalism.LogVandermondeBounds.vandermonde_place_lower_bound eps 5 h0 h1 (by norm_num)
  obtain ⟨x1, hx1⟩ := places_ok eps C cD ch h0 h1 hC hcD hch
  obtain ⟨x2, hx2⟩ := scale_sizes eps cD ch h0 h1 hcD hch
  obtain ⟨x3, hx3⟩ := rank_consts eps C1 C.CGam h0 h1
  obtain ⟨x4, hx4⟩ := hostBounds eps C.P.Cpde h0 h1 hC.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨max (max x1 x2) (max x3 x4), fun s P q1 a b c du Ds he hx h hdu hDs u => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  have hpl := hx1 s P q1 a b c he a1 h u
  obtain ⟨-, -, -, -, -, -, -, hk5⟩ := hx2 s P.R he a2 h.rank
  obtain ⟨r1, r2, r3, hL⟩ := hx3 s P.R he a3 h.rank
  obtain ⟨-, -, -, -, -, rd1, -, rd2, -⟩ := hx4 s P.R P.H he a4 h.rank h.val
  subst he
  let _ := P.H.cmStar
  have hcm := host_cm P.H
  have hk := P.R.m_add_three_le_k
  have hm := P.R.two_le_m
  have hxp : 0 < s.x := by linarith [s.one_lt_alt]
  have hk1 : (1 : ℝ) ≤ P.R.k := by exact_mod_cast (by omega : 1 ≤ P.R.k)
  have hf1 : (1 : ℝ) ≤ P.R.f := by exact_mod_cast f_pos P.R
  have hm0 : (0 : ℝ) ≤ P.R.m := by positivity
  have hv := pi_le_v P.H
  have hv0 : 0 < P.H.v := lt_of_lt_of_le Real.pi_pos hv
  have hlv : Real.log P.H.v ≤ s.L :=
    (Real.log_le_log hv0 (by unfold Host.v; linarith)).trans rd2
  have hD : (1 : ℝ) ≤ (Delv s cD : ℝ) := by
    have : 0 < ⌈s.x ^ cD⌉₊ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hxp _)
    exact_mod_cast this
  have hbp : 0 < s.b := Real.exp_pos _
  have hgb : ∀ i, s.b ^ 8 ≤ (P.H.g i : ℝ) := fun i =>
    (pow_le_pow_left₀ hbp.le (le_mul_of_one_le_left hbp.le hk1) 8).trans (h.val.2.2.2.2.1 i).1
  have hlg : ∀ i, 8 * s.L ≤ Real.log (P.H.g i) := fun i => by
    have := Real.log_le_log (by positivity) (hgb i)
    rw [Real.log_pow] at this
    unfold Scale.b at this
    rw [Real.log_exp] at this
    exact_mod_cast this
  have hg3 : ∀ i, 3 ≤ P.H.g i := fun i => by
    have h2 : 2 ≤ s.b := by have := Real.add_one_le_exp s.L; unfold Scale.b; linarith
    have h3 : (2 : ℝ) ^ 8 ≤ s.b ^ 8 := pow_le_pow_left₀ (by norm_num) h2 8
    have : (3 : ℝ) ≤ P.H.g i := by linarith [hgb i]
    exact_mod_cast this
  have hg1 : ∀ i, (1 : ℝ) ≤ (P.H.g i : ℝ) := fun i => by exact_mod_cast (P.H.g_prime i).one_lt.le
  obtain ⟨i1, i2, i3⟩ := idx_ratio P.R P.H.g P.H.g_prime hg3
  have hDpos : 0 < Ds := by
    refine lt_of_lt_of_le ?_ hDs
    have := mass_pos P.H.E hcm P.R.r
    exact mul_pos (by positivity) (Finset.prod_pos fun τ _ => dimV_row_pos _)
  have hmass := mass_tel h2b P.H.E hcm P.R.k (by omega) (P.R.m - 1)
  have e1 : P.R.k + (P.R.m - 1) = P.R.r := by unfold Ranks.r; omega
  have e2 : P.R.r + 1 = P.R.k - 1 + P.R.m + 1 := by unfold Ranks.r; omega
  rw [e1, e2] at hmass
  unfold Formalism.HermitianLatticesTheory.massRatioRightSide at hmass
  rw [vInv_E, fDeg_E] at hmass
  have key := hC1 s.x s.one_lt_alt.le P.R.f P.R.m P.R.k P.H.v (Delv s cD) (P.H.g 0 : ℝ) (P.H.g 1 : ℝ)
    (fun n => seqOf (P.hcW u (placeNo P.H n)).u) (fun n => seqOf (P.hcW u (placeNo P.H n)).v)
    (fun n => seqOf (P.hcW u (placeNo P.H n)).b) (fun n => seqOf (P.hcW u (placeNo P.H n)).e)
    Ds (du u) _ _ _ _ (fun M => Formalism.HermitianLatticesTheory.lValEta P.H.E M)
    (f_pos P.R) (by omega) (by omega) hk5 hv hlv hD (hg1 0) (hg1 1) (fun n _ => (hpl _).1)
    (mass_pos P.H.E hcm P.R.k) (mass_pos P.H.E hcm P.R.r) i2 i1
    (fun M hM => by
      have hM2 : 2 ≤ M := by have := (Finset.mem_Ico.1 hM).1; omega
      refine ⟨(Formalism.HermitianLattices.GlobalBoundRefinements.log_l_value_field_bound P.H.E hcm M hM2).2.1, ?_⟩
      have := cmField_unramified_massIdentity P.H.E hcm M hM2
      rwa [fDeg_E] at this)
    hmass i3
    (by
      rw [prod_places P.H] at hDs
      simp only [dimV_row] at hDs
      simp only [P.hcW_v u, P.hcW_b u]
      exact hDs)
    (by
      have := hdu u
      rw [prod_places P.H] at this
      simp only [dimV_col] at this
      exact this)
  have hsum : 0 ≤ ∑ j ∈ range P.R.m, (1 / (P.R.f : ℝ)) *
      ∑ ρ ∈ range P.R.f, Real.log (seqOf (P.hcW u (placeNo P.H ρ)).e j * P.H.v / Real.pi) := by
    refine Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) (Finset.sum_nonneg fun ρ _ => Real.log_nonneg ?_)
    rw [one_le_div Real.pi_pos]
    exact hv.trans (le_mul_of_one_le_left hv0.le ((hpl _).2 j (Finset.mem_range.1 hj)))
  have hq : (P.R.m : ℝ) ^ 2 * s.L / P.R.k ≤ s.L := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hq0 : 0 ≤ (P.R.m : ℝ) ^ 2 * s.L / P.R.k := by positivity
  have hC2 : C1 * (s.L + (P.R.m : ℝ) ^ 2 * s.L / P.R.k) ≤ P.R.m * s.L :=
    calc _ ≤ |C1| * (s.L + (P.R.m : ℝ) ^ 2 * s.L / P.R.k) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |C1| * (2 * s.L) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = 2 * |C1| * s.L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right r1 (by linarith)
  have hg : (P.R.m : ℝ) * (16 * s.L) ≤ P.R.m * (Real.log (P.H.g 0) + Real.log (P.H.g 1)) :=
    mul_le_mul_of_nonneg_left (by linarith [hlg 0, hlg 1]) hm0
  have hmain : 15 * (P.R.m * s.L) ≤ 1 / ((P.R.f : ℝ) * P.R.k) * Real.log (Ds / du u) := by
    have key' : _ + _ - C1 * (s.L + (P.R.m : ℝ) ^ 2 * s.L / P.R.k) ≤ _ := key
    linarith
  have hmL : 0 < (P.R.m : ℝ) * s.L := by
    have : (2 : ℝ) ≤ P.R.m := by exact_mod_cast hm
    nlinarith
  have hdu0 : (0 : ℝ) < du u := by
    rcases (Nat.cast_nonneg (α := ℝ) (du u)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hmain
      simp only [div_zero, Real.log_zero, mul_zero] at hmain
      linarith
  have hG : 0 < GamS C s P.R := Real.exp_pos _
  rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hDpos hdu0) _).ne' (Real.rpow_pos_of_pos hG _).ne',
    Real.log_rpow (div_pos hDpos hdu0), Real.log_rpow hG]
  unfold GamS
  rw [Real.log_exp]
  have e3 : -(2 : ℝ) / (P.R.f * P.R.k) * (C.CGam * (P.R.m : ℝ) ^ 5 * P.R.f * s.L) =
      -((2 * C.CGam * (P.R.m : ℝ) ^ 4 / P.R.k) * (P.R.m * s.L)) := by
    field_simp
  have e4 : 2 * C.CGam * (P.R.m : ℝ) ^ 4 / P.R.k ≤ 1 := (div_le_one (by linarith)).2 r3
  have e5 := mul_le_mul_of_nonneg_right e4 hmL.le
  rw [e3]
  linarith
end GlobalTheory.EX.WinLow
