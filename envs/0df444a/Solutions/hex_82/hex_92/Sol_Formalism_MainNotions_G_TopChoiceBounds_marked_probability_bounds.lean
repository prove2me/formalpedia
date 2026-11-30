-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.marked_probability_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:01:01.613908+00:00
-- url     : https://prove2.me/submissions/61ce5a95-2bb3-405d-bd60-2ccf7b64d8b3

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_32.hex_f4.Thm_Formalism_MainNotions_G_TopChoiceBounds_one_quarter_le_one_sub_pow_ceil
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (δ : ℝ) (r : ℕ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10) :
    (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) ≤ markedBound δ r ⌈1 / δ⌉₊ ∧ markedBound δ r ⌈1 / δ⌉₊ ≤ 1 := by
  set u := ⌈1 / δ⌉₊ with hu
  have h1δ : 0 < 1 - δ := by linarith
  have h1δ1 : 1 - δ ≤ 1 := by linarith
  have hq := one_quarter_le_one_sub_pow_ceil δ hδ0 hδ
  rw [← hu] at hq
  have hq1 : (1 - δ) ^ u ≤ 1 := pow_le_one₀ h1δ.le h1δ1
  have hq' : (1 - δ) ^ u ≤ (1 - δ) ^ (u - 1) := pow_le_pow_of_le_one h1δ.le h1δ1 (Nat.sub_le u 1)
  have hq'1 : (1 - δ) ^ (u - 1) ≤ 1 := pow_le_one₀ h1δ.le h1δ1
  have hul : 1 / δ ≤ (u : ℝ) := Nat.le_ceil _
  have huu : (u : ℝ) ≤ 1 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hhalf1 : (u : ℝ) ≤ 2 * ((u / 2 : ℕ) : ℝ) + 1 := by
    have : u ≤ 2 * (u / 2) + 1 := by omega
    exact_mod_cast this
  have hhalf2 : 2 * ((u / 2 : ℕ) : ℝ) ≤ (u : ℝ) := by
    have : 2 * (u / 2) ≤ u := by omega
    exact_mod_cast this
  have hδu : 1 ≤ (u : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hul hδ0.le
    rwa [one_div, inv_mul_cancel₀ hδ0.ne'] at this
  have hδu' : (u : ℝ) * δ ≤ 1 + δ := by
    have := mul_le_mul_of_nonneg_right huu hδ0.le
    have e : (1 / δ + 1) * δ = 1 + δ := by field_simp
    linarith
  have hA : (9 : ℝ) / 20 ≤ ((u / 2 : ℕ) : ℝ) * δ := by nlinarith
  have hA1 : ((u / 2 : ℕ) : ℝ) * δ ≤ 1 := by nlinarith
  have hB : (9 : ℝ) / 80 ≤ ((u / 2 : ℕ) : ℝ) * δ * (1 - δ) ^ (u - 1) := by
    calc (9 : ℝ) / 80 = 9 / 20 * (1 / 4) := by norm_num
      _ ≤ ((u / 2 : ℕ) : ℝ) * δ * (1 - δ) ^ (u - 1) :=
          mul_le_mul hA (hq.trans hq') (by norm_num) (by positivity)
  have hB1 : ((u / 2 : ℕ) : ℝ) * δ * (1 - δ) ^ (u - 1) ≤ 1 := by
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hA1 hq'1 (by positivity) (by norm_num)
      _ = 1 := by norm_num
  unfold markedBound
  constructor
  · calc (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) = (1 / 10) ^ (6 * r + 1) := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ = (1 / 10) ^ (3 * r + 1) * (1 / 10) ^ (3 * r) := by rw [← pow_add]; congr 1; ring
      _ ≤ ((1 - δ) ^ u) ^ (3 * r + 1) * (((u / 2 : ℕ) : ℝ) * δ * (1 - δ) ^ (u - 1)) ^ (3 * r) := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
          · exact pow_le_pow_left₀ (by norm_num) (by linarith) _
          · positivity
          · positivity
  · calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (pow_le_one₀ (by positivity) hq1) (pow_le_one₀ (by positivity) hB1)
          (by positivity) (by norm_num)
      _ = 1 := by norm_num
end Formalism.MainNotions.G.TopChoiceBounds
