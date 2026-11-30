-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.long_cut_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:28:10.568595+00:00
-- url     : https://prove2.me/submissions/c4b148e8-df1a-4887-ae1d-c258dda9b529

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Theorems.hex_3a.hex_a6.Thm_Formalism_L2_SG_Pf_CarrierSz_del_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT : ℝ} (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (C₆ : ℝ) (hC6 : 0 ≤ C₆) (hCl : ClCut C₆ ≤ Cl) :
    6 * (20 * ((D.R.rS : ℝ) + 1)) ^ 3 + 6 * (20 * ((D.R.rS : ℝ) + 1)) ≤ (D.s.Del : ℝ) / 2 - 5 / 2 ∧
    C₆ * ((D.R.k : ℝ) * (20 * ((D.R.rS : ℝ) + 1)) * ((D.R.rS : ℝ) + 1) ^ 2 +
      (20 * ((D.R.rS : ℝ) + 1)) ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2) ≤ (D.s.Del : ℝ) / 2 - 5 / 2 := by
  have hCl1 : 1 ≤ Cl := le_trans (le_max_left _ _) hCl
  have hCl2 : (420 * C₆ + 48125) / 8 ≤ Cl := le_trans (le_max_right _ _) hCl
  have hD := del_ge D large₂ h hCl1
  obtain ⟨-, -, hmf, hfk, -⟩ := h
  have hmR : (D.R.m : ℝ) = 2 * ((D.R.rS : ℝ) + 1) := by
    have h2 : D.R.m = 2 * D.R.rS + 2 := by
      unfold Formalism.BasicNotions.Ranks.rS; obtain ⟨a, ha⟩ := D.R.m_even; have := D.R.two_le_m; omega
    have : (D.R.m : ℝ) = 2 * (D.R.rS : ℝ) + 2 := by exact_mod_cast h2
    linarith
  have hf : (D.R.m : ℝ) ^ 4 ≤ D.R.f := by exact_mod_cast hmf
  have hk1 : (D.R.f : ℝ) ≤ D.R.k := by exact_mod_cast hfk
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  generalize hR : (D.R.rS : ℝ) + 1 = R at hmR ⊢
  generalize hk : (D.R.k : ℝ) = k at hk1 hD ⊢
  have hR1 : 1 ≤ R := by nlinarith
  have hR3 : R ^ 3 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hRR : R ≤ R ^ 4 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR4 : 1 ≤ R ^ 4 := one_le_pow₀ hR1
  have hm4 : (16 : ℝ) ≤ (D.R.m : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hm2 4
    norm_num at this ⊢; linarith
  have hk1' : 1 ≤ k := by linarith
  have hP1 : R ^ 4 ≤ k * R ^ 4 := by nlinarith
  have hPk : k * R ^ 3 ≤ k * R ^ 4 := by nlinarith
  have hkf : 16 * (k * R ^ 4) ≤ k * (D.R.f : ℝ) := by
    have h16 : 16 * R ^ 4 = (D.R.m : ℝ) ^ 4 := by rw [hmR]; ring
    nlinarith
  have hDel : 16 * Cl * (k * R ^ 4) ≤ (D.s.Del : ℝ) := by
    have := mul_le_mul_of_nonneg_left hkf (by linarith : (0 : ℝ) ≤ Cl)
    linarith
  have hbig : (420 * C₆ + 48125) * (k * R ^ 4) ≤ 8 * Cl * (k * R ^ 4) := by
    have hP0 : 0 ≤ k * R ^ 4 := by nlinarith
    nlinarith
  refine ⟨?_, ?_⟩
  · nlinarith
  · have : C₆ * (k * (20 * R) * R ^ 2 + (20 * R) ^ 2 * R ^ 2) ≤ C₆ * (420 * (k * R ^ 4)) := by
      apply mul_le_mul_of_nonneg_left _ hC6
      nlinarith
    nlinarith
end Formalism.L2.SG.Pf.CarrierSz
