-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.tops_choice_of_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:58:52.330516+00:00
-- url     : https://prove2.me/submissions/8186b7f1-0f14-4341-94e1-aaf33c84d300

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
import Theorems.hex_81.hex_db.Thm_Formalism_MainNotions_G_TopChoiceBounds_bad_orbit_prob_eq_conditional
import Theorems.hex_75.hex_ad.Thm_Formalism_G0_Top_choice_of_tops_refined
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a2.hex_4c.Thm_Formalism_MainNotions_J_delta1_le_one
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos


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
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (Cb : ℝ) (hR : TopsChoiceInequality D L Cb) : CornerGLContinuity.BadPrimeBound D L X Cb := by
  classical
  intro h hh t
  obtain ⟨i₀, hi₀, e⟩ := bad_orbit_prob_eq_conditional X L.sc.delta1 h t
  have hd : addOrderOf h ∣ D.R.n := by
    have := addOrderOf_dvd_card (x := h)
    rwa [D.R.card_A] at this
  obtain ⟨hn, hb⟩ := hR (addOrderOf h) hd hh
  have hδ0 := J.delta1_pos L.sc
  have hδ1 := J.delta1_le_one L.sc
  have hu : 1 ≤ goodU L.sc.delta1 := by
    unfold goodU
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hc := Formalism.G0.Top.choice_of_tops_refined (addOrderOf h) L.sc.delta1 (L2 D L.sc) (KG L.sc) (rG L.sc)
    (goodU L.sc.delta1) (orbitSmallMultiplicity (rG L.sc) (hG L.sc) L.sc.x) (Gp L.sc) (N1 L.sc) i₀ hδ0.le hδ1
    (by unfold rG; omega) hu hn hi₀
  calc _ = L.sc.delta1 * _ := by convert e
    _ ≤ L.sc.delta1 * (Cb * L.sc.x ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left (le_trans hc hb) hδ0.le
    _ = _ := by ring
end Formalism.MainNotions.G.TopChoiceBounds
