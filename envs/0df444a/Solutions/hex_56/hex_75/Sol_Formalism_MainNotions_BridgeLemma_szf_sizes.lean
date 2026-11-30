-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:36:08.170138+00:00
-- url     : https://prove2.me/submissions/0ab6b0f7-5f96-403a-91a9-2006838cf4fb

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_57.hex_3c.Thm_Formalism_MainNotions_BridgeLemma_szf_card_Tau
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L
import Theorems.hex_69.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_one_le_f
import Theorems.hex_ae.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_lt_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (n4 n5 : ℕ) (hcT : 0 < cT) (hCl1 : (2 * n4 + 2 * n5 + 4 : ℝ) ≤ Cl) (hCl2 : (n4 + 2 * n5 + 1 : ℝ) ≤ Cl * cT)
    (u u' : D.what₂.Word) :
    ((D.R.k : ℝ) ^ n4) ^ 2 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) ^ 4 ≤ (D.s.Del : ℝ) ∧
    (D.R.k : ℝ) ^ n4 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) ≤ Real.sqrt (Tr D u * Tr D u') := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a16, -, -, -, a20, -, -, a23, -, a25⟩ := hH
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D
  have hk1 : (1 : ℝ) ≤ D.R.k := by linarith
  have hk0 : (0 : ℝ) ≤ D.R.k := by linarith
  have hT := Tr_pos D u
  have hL1 := one_le_L large₂
  have hf1 := one_le_f D
  have hb1 := one_lt_b large₂
  have hb0 : (0 : ℝ) ≤ large₂.sc.b := by linarith
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  constructor
  · have e1 : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * D.R.f * large₂.sc.L := by
      have : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * D.R.f := le_mul_of_one_le_right hk0 hf1
      exact le_trans this (le_mul_of_one_le_right (by positivity) hL1)
    have e2 : (D.R.k : ℝ) ^ Cl ≤ ((D.R.k : ℝ) * D.R.f * large₂.sc.L) ^ Cl := Real.rpow_le_rpow hk0 e1 a25.le
    have e3 : (D.R.k : ℝ) ^ (((2 * n4 + 2 * n5 + 4 : ℕ) : ℝ)) ≤ (D.R.k : ℝ) ^ Cl :=
      Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; exact hCl1)
    rw [Real.rpow_natCast] at e3
    calc ((D.R.k : ℝ) ^ n4) ^ 2 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) ^ 4 = (D.R.k : ℝ) ^ (2 * n4 + 2 * n5 + 4) := by ring
      _ ≤ (D.s.Del : ℝ) := le_trans e3 (le_trans e2 a20)
  · have hne0 : Nonempty D.what₂.Tau := by
      rw [← Fintype.card_pos_iff, szf_card_Tau]
      exact_mod_cast (lt_of_lt_of_le one_pos hf1 : (0 : ℝ) < D.R.f)
    obtain ⟨τ0⟩ := hne0
    have hm1 : 1 ≤ D.R.m := le_trans (by norm_num) D.R.two_le_m
    have hbk : (D.R.k : ℝ) ^ (Cl / 2) ≤ large₂.sc.b := by
      have e1 : (D.R.k : ℝ) ^ Cl ≤ large₂.sc.b ^ (2 : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (a16 τ0 1 le_rfl hm1).1) (a16 τ0 1 le_rfl hm1).2
      have e2 := Real.rpow_le_rpow (by positivity) e1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [← Real.rpow_mul hk0, ← Real.rpow_mul hb0] at e2
      have e3 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [e3, Real.rpow_one, show Cl * (1 / 2) = Cl / 2 by ring] at e2
      exact e2
    have hbT : (D.R.k : ℝ) ^ n4 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) ≤ large₂.sc.b ^ (cT * (D.R.m : ℝ)) := by
      have e1 : ((D.R.k : ℝ) ^ (Cl / 2)) ^ (cT * (D.R.m : ℝ)) ≤ large₂.sc.b ^ (cT * (D.R.m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbk (by positivity)
      rw [← Real.rpow_mul hk0] at e1
      have e2 : (D.R.k : ℝ) ^ (((n4 + 2 * n5 + 1 : ℕ) : ℝ)) ≤ (D.R.k : ℝ) ^ (Cl / 2 * (cT * (D.R.m : ℝ))) := by
        refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
        push_cast
        have hp : 0 ≤ Cl * cT := by positivity
        have h1 : Cl * cT * 1 ≤ Cl * cT * ((D.R.m : ℝ) / 2) := mul_le_mul_of_nonneg_left (by linarith) hp
        have h2 : Cl / 2 * (cT * (D.R.m : ℝ)) = Cl * cT * ((D.R.m : ℝ) / 2) := by ring
        rw [h2]
        linarith
      rw [Real.rpow_natCast] at e2
      calc (D.R.k : ℝ) ^ n4 * ((D.R.k : ℝ) ^ n5) ^ 2 * (D.R.k : ℝ) = (D.R.k : ℝ) ^ (n4 + 2 * n5 + 1) := by ring
        _ ≤ _ := le_trans e2 e1
    refine le_trans hbT (Real.le_sqrt_of_sq_le ?_)
    rw [sq]
    exact mul_le_mul (a23 u).1 (a23 u').1 (by positivity) hT.le
end Formalism.MainNotions.BridgeLemma
