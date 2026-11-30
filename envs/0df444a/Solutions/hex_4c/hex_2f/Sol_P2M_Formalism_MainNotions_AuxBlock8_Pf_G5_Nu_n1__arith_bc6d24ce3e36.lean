-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:12:42.683858+00:00
-- url     : https://prove2.me/submissions/b87a3f86-932b-4997-bef4-1ad29c901209

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (C f Nm la X' xn Y b : ℝ) (hC0 : 0 ≤ C) (hf0 : 0 ≤ f) (hN0 : 0 ≤ Nm) (hl0 : 0 ≤ la) (hxn0 : 0 ≤ xn)
    (hC : C ≤ Y) (hf : f ≤ Y) (hN : Nm ≤ Y) (hl : la ≤ Y) (hxn : xn ≤ Y) (hX : 1 ≤ X') (hY : 10 ≤ Y)
    (hb : Y ^ 7 * X' ≤ b) : C * f * (Nm ^ 2 * la + la ^ 2 / Real.log 2) * (X' * xn + 2) ≤ b := by
  have hY0 : 0 ≤ Y := by linarith
  have hX0 : 0 ≤ X' := by linarith
  have hl2 := Real.log_two_gt_d9
  have hlpos : 0 < Real.log 2 := by linarith
  have m1 : Nm ^ 2 * la ≤ Y ^ 2 * Y := mul_le_mul (pow_le_pow_left₀ hN0 hN 2) hl hl0 (sq_nonneg _)
  have m2 : la ^ 2 / Real.log 2 ≤ 2 * Y ^ 2 := by
    rw [div_le_iff₀ hlpos]
    nlinarith [pow_le_pow_left₀ hl0 hl 2, sq_nonneg Y]
  have mid0 : 0 ≤ Nm ^ 2 * la + la ^ 2 / Real.log 2 :=
    add_nonneg (mul_nonneg (sq_nonneg _) hl0) (div_nonneg (sq_nonneg _) hlpos.le)
  have mid : Nm ^ 2 * la + la ^ 2 / Real.log 2 ≤ 2 * Y ^ 3 := by nlinarith [sq_nonneg Y]
  have h2 : X' * xn + 2 ≤ X' * (2 * Y) := by nlinarith
  have a1 : C * f ≤ Y * Y := mul_le_mul hC hf hf0 hY0
  have a2 : C * f * (Nm ^ 2 * la + la ^ 2 / Real.log 2) ≤ Y * Y * (2 * Y ^ 3) :=
    mul_le_mul a1 mid mid0 (mul_nonneg hY0 hY0)
  have a3 := mul_le_mul a2 h2 (by nlinarith [mul_nonneg hX0 hxn0])
    (mul_nonneg (mul_nonneg hY0 hY0) (mul_nonneg (by norm_num) (pow_nonneg hY0 3)))
  have h10 : (10 : ℝ) ≤ Y := hY
  have h4 : 4 * Y ^ 6 ≤ Y ^ 7 := by nlinarith [pow_nonneg hY0 6]
  nlinarith [mul_le_mul_of_nonneg_right h4 hX0]
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
