-- Prove2me | solution 1 for GlobalTheory.Core.Rk.GamLe.code_room
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:21.901849+00:00
-- url     : https://prove2.me/submissions/87641a3a-1bf9-492e-8c45-2c90d7c5285f

import Mathlib
import Definitions.hex_4a.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MiPinnedWithFinIff
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
import Definitions.hex_9a.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VanishingGramTermsBoundParams
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaSourceAction
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotInhAbsOfGamLe
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
variable (E : D7 → ℝ → ℝ → Prop)
variable {E}
namespace GlobalTheory.Core.Rk
namespace GamLe
theorem _root_.solution {D : D7} {L C' Cl Cg cb Cu cT CT : ℝ} (h : GamLe D L C') (hH : Deg.HypL D L C' Cl Cg cb Cu cT CT)
    (u : D.what₂.Word) : C' * (D.mem u).A.GamP ^ 2 ≤ 2 ^ (D.R.k - 3) := by
  obtain ⟨hx, hk, -⟩ := one_le_mfL hH
  have hG : 0 < (D.mem u).A.GamP := one_pos.trans (D.mem u).A.one_lt_gammaP
  rcases le_or_gt C' 0 with h0 | h0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)) (by positivity)
  have hC : C' ≤ D.R.k := by
    have : C' * mfL D L ≤ D.R.k := le_trans (le_of_eq (by unfold mfL; ring)) hH.2.1
    nlinarith
  have he : Real.exp (1 / 4) ≤ 4 / 3 := by
    have h1 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    refine le_of_not_gt fun h2 => ?_
    have h3 : (4 / 3 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) h2.le 4
    have := Real.exp_one_lt_d9
    norm_num at h3
    linarith
  have h2 : (D.mem u).A.GamP ^ 2 ≤ (4 / 3 : ℝ) ^ D.R.k := by
    calc (D.mem u).A.GamP ^ 2 = Real.exp (2 * Real.log (D.mem u).A.GamP) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hG]
      _ ≤ Real.exp ((D.R.k : ℝ) * (1 / 4)) := Real.exp_le_exp.2 (by have := h.le_k hH u; linarith)
      _ = Real.exp (1 / 4) ^ D.R.k := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _
  have h3 : ∀ n : ℕ, 16 ≤ n → 8 * ((n : ℝ) * (4 / 3) ^ n) ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
      have hp : (0 : ℝ) < (4 / 3) ^ n := by positivity
      rw [pow_succ, pow_succ]
      push_cast
      nlinarith
  have h4 := h3 _ hk
  have h5 : (2 : ℝ) ^ D.R.k = 8 * 2 ^ (D.R.k - 3) := by
    rw [show D.R.k = 3 + (D.R.k - 3) by omega, pow_add]
    norm_num
  have h6 : C' * (D.mem u).A.GamP ^ 2 ≤ D.R.k * (4 / 3 : ℝ) ^ D.R.k := mul_le_mul hC h2 (by positivity) (by positivity)
  linarith
end GamLe
end GlobalTheory.Core.Rk
