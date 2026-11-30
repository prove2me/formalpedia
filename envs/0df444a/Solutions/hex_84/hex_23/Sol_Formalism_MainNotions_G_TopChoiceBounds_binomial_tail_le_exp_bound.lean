-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.binomial_tail_le_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:56:47.4725+00:00
-- url     : https://prove2.me/submissions/0dbc4d7b-854b-4270-9c23-ce9a26809ba9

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
import Theorems.hex_07.hex_e2.Thm_Formalism_MainNotions_G_TopChoiceBounds_binomial_tail_le_choose_mul_pow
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
theorem _root_.solution (G N : ℕ) (hN : 0 < N) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    binUpper G δ N ≤ (Real.exp 1 * G * δ / N) ^ N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (N : ℝ) ^ N / N.factorial ≤ Real.exp N := Real.pow_div_factorial_le_exp (N : ℝ) hNr.le N
  have hexp : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by rw [← Real.exp_nat_mul, mul_one]
  have hch : (G.choose N : ℝ) ≤ (G : ℝ) ^ N / N.factorial := Nat.choose_le_pow_div N G
  have hf0 : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  calc binUpper G δ N ≤ (G.choose N : ℝ) * δ ^ N := binomial_tail_le_choose_mul_pow G N h0 h1
    _ ≤ (G : ℝ) ^ N / N.factorial * δ ^ N := mul_le_mul_of_nonneg_right hch (pow_nonneg h0 _)
    _ = ((G : ℝ) ^ N * δ ^ N / (N : ℝ) ^ N) * ((N : ℝ) ^ N / N.factorial) := by
        field_simp
    _ ≤ ((G : ℝ) ^ N * δ ^ N / (N : ℝ) ^ N) * (Real.exp 1) ^ N := by
        apply mul_le_mul_of_nonneg_left (hexp ▸ hfac)
        positivity
    _ = _ := by
        rw [div_pow, mul_pow, mul_pow]
        ring
end Formalism.MainNotions.G.TopChoiceBounds
