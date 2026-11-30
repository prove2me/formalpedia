-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.basic_scale_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:45.380476+00:00
-- url     : https://prove2.me/submissions/d42f566a-8bd9-4452-b72a-021c89d5da01

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k m f L C' CG CN : ℝ) (hm : 2 ≤ m) (hf : 2 ≤ f) (hL : 1 < L) (a1 : 8 * CG ≤ C')
    (a2 : C' * m ^ 5 * f * L ≤ k) (hCG1 : 1 ≤ CG) (hCGN : CN + 1 ≤ CG) :
    64 * L ≤ m ^ 5 * f * L ∧ 8 * (m ^ 5 * f * L) ≤ k ∧ CN * (m ^ 5 * f * L) ≤ k / 8 ∧ m ≤ m ^ 5 * f * L := by
  have hm0 : 0 ≤ m := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hm5 : (32:ℝ) ≤ m ^ 5 := by
    calc (32:ℝ) = 2 ^ 5 := by norm_num
      _ ≤ m ^ 5 := pow_le_pow_left₀ (by norm_num) hm 5
  have hm4 : (16:ℝ) ≤ m ^ 4 := by
    calc (16:ℝ) = 2 ^ 4 := by norm_num
      _ ≤ m ^ 4 := pow_le_pow_left₀ (by norm_num) hm 4
  have hX0 : 0 ≤ m ^ 5 * f * L := mul_nonneg (mul_nonneg (pow_nonneg hm0 5) hf0) hL0
  have h64 : 64 ≤ m ^ 5 * f := by
    have := mul_le_mul hm5 hf (by norm_num) (pow_nonneg hm0 5)
    linarith
  have h32 : 32 ≤ m ^ 4 * f := by
    have := mul_le_mul hm4 hf (by norm_num) (pow_nonneg hm0 4)
    linarith
  have hY : 1 ≤ m ^ 4 * f * L := by
    have := mul_le_mul h32 hL.le (by norm_num) (mul_nonneg (pow_nonneg hm0 4) hf0)
    linarith
  have hC8 : 8 ≤ C' := by linarith
  have e1 : C' * (m ^ 5 * f * L) = C' * m ^ 5 * f * L := by ring
  have b1 := mul_le_mul_of_nonneg_right hC8 hX0
  have b2 := mul_le_mul_of_nonneg_right (by linarith : CN ≤ C' / 8) hX0
  have e2 : C' / 8 * (m ^ 5 * f * L) = (C' * (m ^ 5 * f * L)) / 8 := by ring
  refine ⟨mul_le_mul_of_nonneg_right h64 hL0, by linarith, by linarith, ?_⟩
  have e3 : m ^ 5 * f * L = m * (m ^ 4 * f * L) := by ring
  rw [e3]
  exact le_mul_of_one_le_right hm0 hY
end Formalism.MainNotions.BridgeLemma
