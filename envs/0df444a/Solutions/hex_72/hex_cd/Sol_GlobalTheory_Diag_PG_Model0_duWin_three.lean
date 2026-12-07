-- Prove2me | solution 1 for GlobalTheory.Diag.PG.Model0.duWin_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:15.314433+00:00
-- url     : https://prove2.me/submissions/67641f7a-e9f5-4caa-b2a6-3a8ac0dba86e

import Mathlib
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_79.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobalRowsOfSizeParameters
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_db.hex_58.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_f_le_k
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_88.hex_9d.Thm_GlobalTheory_Mem_ColsModel_T_win
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model0
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace GlobalTheory.Diag.PG.Model0
theorem _root_.solution (D : D7)
    (hr : ∀ u, (D.duS u : ℝ) = ((D.mem u).A.duStar : ℝ) * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f) : DuWin D 3 := by
  intro u
  have hG : 0 < (D.mem u).A.GamP := lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have hD := (D.mem u).A.Dstar_pos
  have hd : (0 : ℝ) < (D.mem u).A.duStar := by exact_mod_cast (D.mem u).A.duStar_pos
  have hk : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
  have hf : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
  have hfk : D.R.f ≤ D.R.k := D.R.f_le_k
  have hN : (0 : ℝ) < (D.R.f : ℝ) * D.R.k := by positivity
  obtain ⟨w1, w2⟩ := D.T_win u
  set T : ℝ := ((D.mem u).A.T : ℝ) with hT
  set S : ℝ := (D.mem u).A.Tstar with hS
  have hS0 : 0 < S := by rw [hS]; unfold ColumnsAtT.Tstar ColumnsAtT.Xu; positivity
  have hT2 : (2 : ℝ) ≤ T := by rw [hT]; exact_mod_cast (D.mem u).A.T_prime.two_le
  have key : (D.mem u).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar = (D.mem u).A.duStar * S ^ (D.R.f * D.R.k) := by
    rw [hS, ← D.Dstar_eq u]
    unfold ColumnsAtT.Tstar ColumnsAtT.Xu
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hG.le]
    push_cast
    rw [one_div_mul_cancel hN.ne', div_mul_cancel₀ _ hN.ne', Real.rpow_one, ← Real.rpow_intCast]
    push_cast
    field_simp
  have hTk : 2 * (D.R.f : ℝ) ≤ T ^ D.R.k := by
    have a : 2 * D.R.k ≤ 2 ^ D.R.k := by
      obtain ⟨j, hj⟩ : ∃ j, D.R.k = j + 1 := ⟨D.R.k - 1, by omega⟩
      rw [hj, pow_succ]
      have := Nat.lt_two_pow_self (n := j)
      omega
    have b : (2 : ℝ) * D.R.f ≤ 2 ^ D.R.k := by exact_mod_cast (by omega : 2 * D.R.f ≤ 2 ^ D.R.k)
    exact b.trans (pow_le_pow_left₀ (by norm_num) hT2 _)
  have hf1 : (1 : ℝ) ≤ D.R.f := by exact_mod_cast hf
  have hTp : 0 < T ^ D.R.k := by positivity
  rw [key, hr u]
  constructor
  · have a : S ^ (D.R.f * D.R.k) ≤ (T ^ D.R.k) ^ D.R.f := by
      rw [← pow_mul, mul_comm D.R.k]; exact pow_le_pow_left₀ hS0.le w1 _
    have hq : 1 / T ^ D.R.k ≤ 1 := by rw [div_le_one hTp]; linarith
    have b := one_add_mul_le_pow (a := -(1 / T ^ D.R.k)) (by linarith [show 0 ≤ 1 / T ^ D.R.k by positivity]) D.R.f
    have c : (D.R.f : ℝ) * (1 / T ^ D.R.k) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hTp]; linarith
    have e : (T ^ D.R.k - 1) ^ D.R.f = (T ^ D.R.k) ^ D.R.f * (1 + -(1 / T ^ D.R.k)) ^ D.R.f := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have g : (1 : ℝ) / 2 ≤ (1 + -(1 / T ^ D.R.k)) ^ D.R.f := by linarith
    have hp : 0 < (T ^ D.R.k) ^ D.R.f := by positivity
    have : S ^ (D.R.f * D.R.k) / 3 ≤ (T ^ D.R.k - 1) ^ D.R.f := by rw [e]; nlinarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this hd.le
  · have a : (T ^ D.R.k - 1) ^ D.R.f ≤ T ^ (D.R.f * D.R.k) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have b : T ^ (D.R.f * D.R.k) ≤ ((1 + 1 / ((D.R.f : ℝ) * D.R.k)) * S) ^ (D.R.f * D.R.k) :=
      pow_le_pow_left₀ (by linarith) w2 _
    have c : (1 + 1 / ((D.R.f : ℝ) * D.R.k)) ^ (D.R.f * D.R.k) ≤ 3 := by
      have c1 : 1 + 1 / ((D.R.f : ℝ) * D.R.k) ≤ Real.exp (1 / ((D.R.f : ℝ) * D.R.k)) := by
        linarith [Real.add_one_le_exp (1 / ((D.R.f : ℝ) * D.R.k))]
      refine (pow_le_pow_left₀ (by positivity) c1 _).trans ?_
      rw [← Real.exp_nat_mul]
      push_cast
      rw [mul_one_div_cancel hN.ne']
      linarith [Real.exp_one_lt_d9]
    rw [mul_pow] at b
    have hp : 0 < S ^ (D.R.f * D.R.k) := by positivity
    have : (T ^ D.R.k - 1) ^ D.R.f ≤ S ^ (D.R.f * D.R.k) * 3 := by nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hd.le
end GlobalTheory.Diag.PG.Model0
