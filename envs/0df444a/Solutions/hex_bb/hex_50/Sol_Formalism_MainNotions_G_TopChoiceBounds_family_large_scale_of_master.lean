-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_large_scale_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:22:35.25477+00:00
-- url     : https://prove2.me/submissions/14bbae28-4283-4d14-bc65-40f5e396c707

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
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos
import Theorems.hex_2e.hex_55.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_lt
import Theorems.hex_3f.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_const_le_rpow_eventually
import Theorems.hex_5a.hex_41.Thm_Formalism_MainNotions_G_TopChoiceBounds_two_mul_first_length_le_window
import Theorems.hex_8b.hex_49.Thm_Formalism_MainNotions_G_TopChoiceBounds_window_length_lt_tile_length
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_ac.hex_92.Thm_Formalism_MainNotions_FamCore_L_ez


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
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hL : CornerGLContinuity.FamilyOrbitPositionsAndSizeBounds Fm) : CornerGLContinuity.FamilyLargeScaleOfInertPrimesLarge Fm := by
  rintro ⟨xI, hI⟩
  have he := family_eps_pos Fm
  have he2 := family_eps_lt Fm
  obtain ⟨i0⟩ := Fm.Ix_zero
  obtain ⟨xG, hGG⟩ := (hL 0 i0).2.2 eps he he2
  have ev := (const_le_rpow_eventually (((2 * ⌈620 / Fm.ez⌉₊ : ℕ) : ℝ) + 1) (eps / 8) (by positivity)).and
    (Filter.eventually_gt_atTop Fm.x1)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max (max x0 xI) xG, fun x hx i => ?_⟩
  have b1 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have b2 : xI ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have b3 : xG ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨a1, a3⟩ := hx0 x b1
  have hLx := Fm.L_x x i a3
  have hLe := Fm.L_eps x i
  refine ⟨?_, fun p hp hc => two_mul_first_length_le_window _ _ hp hc, ?_⟩
  · apply window_length_lt_tile_length (Fm.L x i) (hI x b2 i) (Fm.sizes x a3 i).2.2.1
    rw [hLx, hLe, Fm.L_ez]; exact a1
  · intro n' hn
    rw [hLx, hLe] at hn
    have := hGG x b3 n' hn
    unfold Gp rG KG Formalism.MainNotions.G.hG Scale.delta1
    rw [hLx, hLe]
    exact this
end Formalism.MainNotions.G.TopChoiceBounds
