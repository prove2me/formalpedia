-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_tops_statement_of_mertens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:21.428575+00:00
-- url     : https://prove2.me/submissions/ce826686-9b16-43e0-bae3-ee3b0895b7b0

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
import Theorems.hex_44.hex_f5.Thm_Formalism_MainNotions_G_TopChoiceBounds_tops_share_bound
import Theorems.hex_b4.hex_4c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bm_big
import Theorems.hex_32.hex_60.Thm_Formalism_MainNotions_J_tops_share_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (Cb : ℝ) (hCb : 0 ≤ Cb) (hM : CornerGLContinuity.FamilyMertensBound Fm)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, J.TopsOK (Fm.Gx x i) Cb (Fm.D x i).host.TT) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, AuxBlock8.adm2 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) := by
  obtain ⟨xa, h⟩ := h
  obtain ⟨i0⟩ := Fm.Ix_zero
  have heps : 0 < eps := by
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  refine ⟨max xa (max (Fm.x1 + 1) ((16 * Cb + 1) ^ (3 / (2 * eps)))), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
    linarith
  have hxc : (16 * Cb + 1) ^ (3 / (2 * eps)) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hxc
  refine tops_share_bound (Fm.Gx x i) Cb _ hCb (h x (le_trans (le_max_left _ _) hx) i) (bm_sum_le (hM x i)) ?_
  rw [Fm.L_x x i hx1, Fm.L_eps]
  have := bm_big heps Cb hCb hx0 hxc
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
