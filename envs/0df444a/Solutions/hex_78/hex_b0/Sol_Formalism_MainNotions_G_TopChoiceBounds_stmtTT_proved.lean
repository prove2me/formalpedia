-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.stmtTT_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:47:09.203026+00:00
-- url     : https://prove2.me/submissions/90cfe88f-803a-4d78-ace2-659a5f285f89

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
import Theorems.hex_1d.hex_09.Thm_Formalism_MainNotions_G_TopChoiceBounds_bm_sum_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1d.hex_f6.Thm_Formalism_MainNotions_J_tops_exist_of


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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (Cb : ℝ) : CornerGLContinuity.SegmentEndpointChoiceAt D L Cb := by
  classical
  rintro X ⟨h6, hM, h16, hCb, hx, h32⟩
  obtain ⟨T, h1, h2, h3⟩ := J.tops_exist_of X Cb h6 h16 h32
  refine ⟨T, h1, h2, le_trans h3 ?_⟩
  have hx0 : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have hS := bm_sum_le (L := L) hM
  have hS0 : 0 ≤ ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p :=
    Finset.sum_nonneg (fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  have hx2 : 0 ≤ L.sc.x ^ (-2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hsplit : L.sc.x ^ (-2 + L.sc.eps) = L.sc.x ^ (-2 : ℝ) * L.sc.x ^ L.sc.eps := Real.rpow_add hx0 _ _
  rw [hsplit]
  have hn : L.sc.delta1 * D.R.n ≤ 2 * (T.card : ℝ) := by linarith
  have hn0 : 0 ≤ L.sc.delta1 * D.R.n := by linarith
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  calc 4 * (Cb * L.sc.x ^ (-2 : ℝ)) * L.sc.delta1 * D.R.n * ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p
      = (4 * Cb * L.sc.x ^ (-2 : ℝ)) * ((L.sc.delta1 * D.R.n) * ∑ p ∈ largeOrderResiduePrimes L, Real.log p / p) := by ring
    _ ≤ (4 * Cb * L.sc.x ^ (-2 : ℝ)) * ((2 * (T.card : ℝ)) * (2 * L.sc.x ^ (L.sc.eps / 3))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hn hS hS0 (by positivity)
    _ = (T.card : ℝ) * (L.sc.x ^ (-2 : ℝ) * (16 * Cb * L.sc.x ^ (L.sc.eps / 3))) := by ring
    _ ≤ (T.card : ℝ) * (L.sc.x ^ (-2 : ℝ) * L.sc.x ^ L.sc.eps) := by
        apply mul_le_mul_of_nonneg_left _ hT0
        exact mul_le_mul_of_nonneg_left hx hx2
end Formalism.MainNotions.G.TopChoiceBounds
