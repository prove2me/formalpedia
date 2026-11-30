-- Prove2me | solution 1 for GlobalTheory.EX.excluded_count_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:26.792136+00:00
-- url     : https://prove2.me/submissions/acf85ec9-ca3e-4792-8b57-ed249823bf93

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_d6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivLeRpowThreeQuarters
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTwoLargeNormOnePrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution {Y r : ℝ} (hY : 1 ≤ Y) (hr : 1 ≤ r) (h : 20 * r ^ 3 < Y ^ ((3 : ℝ) / 20)) :
    (3 * r + 1) * (1 + 2 * r ^ 2 * (Y ^ ((3 : ℝ) / 4) + 1)) < Y ^ ((9 : ℝ) / 10) := by
  have hP : 1 ≤ Y ^ ((3 : ℝ) / 4) := Real.one_le_rpow hY (by norm_num)
  have hs : Y ^ ((9 : ℝ) / 10) = Y ^ ((3 : ℝ) / 20) * Y ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  rw [hs]
  generalize Y ^ ((3 : ℝ) / 4) = P at hP ⊢
  have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have h1 : 1 ≤ r ^ 2 * P := one_le_mul_of_one_le_of_one_le hr2 hP
  have h2 : r ^ 2 ≤ r ^ 2 * P := le_mul_of_one_le_right (by positivity) hP
  have h3 : 1 + 2 * r ^ 2 * (P + 1) ≤ 5 * (r ^ 2 * P) := by nlinarith
  calc (3 * r + 1) * (1 + 2 * r ^ 2 * (P + 1)) ≤ (4 * r) * (5 * (r ^ 2 * P)) :=
        mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    _ = 20 * r ^ 3 * P := by ring
    _ < _ := mul_lt_mul_of_pos_right h (by linarith)
end GlobalTheory.EX
