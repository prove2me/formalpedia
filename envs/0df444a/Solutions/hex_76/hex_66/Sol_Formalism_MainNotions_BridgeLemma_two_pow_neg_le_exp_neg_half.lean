-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.two_pow_neg_le_exp_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:40:57.626246+00:00
-- url     : https://prove2.me/submissions/73d959c1-0fab-4096-bba5-81f2d5cb49de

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
theorem _root_.solution (k m r : ℝ) (hk : 2000 ≤ k) (hmk : m ≤ k / 8) (hrm : 2 * r + 2 = m) :
    (2 : ℝ) ^ (-(k - 2 * r - 5)) ≤ Real.exp (-(k / 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have hl := Real.log_two_gt_d9
  have hpos : 0 ≤ k - 2 * r - 5 := by linarith
  have h1 := mul_le_mul_of_nonneg_right hl.le hpos
  have e : Real.log 2 * -(k - 2 * r - 5) = -(Real.log 2 * (k - 2 * r - 5)) := by ring
  rw [e]
  linarith
end Formalism.MainNotions.BridgeLemma
