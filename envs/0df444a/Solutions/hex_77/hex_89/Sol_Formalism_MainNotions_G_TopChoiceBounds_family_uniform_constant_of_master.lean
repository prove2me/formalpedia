-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_uniform_constant_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:39.75813+00:00
-- url     : https://prove2.me/submissions/4078d5ee-495d-49c0-a359-cd2aa88cb4c8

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
import Theorems.hex_9d.hex_5e.Thm_Formalism_MainNotions_G_TopChoiceBounds_uniform_constant_of_master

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hL : CornerGLContinuity.FamilyOrbitPositionsAndSizeBounds Fm) :
    ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      Formalism.MainNotions.AuxBlock8.adm1 (Fm.D x i) (Fm.L x i) (Fm.Gx x i) C := by
  obtain ⟨i0⟩ := Fm.Ix_zero
  have heps : 0 < eps := by
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  obtain ⟨Ce, h0, h⟩ := uniform_constant_of_master (Fm.D 0 i0) (hL 0 i0) (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (2 + 8 * eps)
    (by omega) (by linarith)
  refine ⟨Ce, h0, max (Fm.x1 + 1) 3, fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_left _ _) hx
    linarith
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  refine h (Fm.D x i) (Fm.L x i) (Fm.Gx x i) ?_ ?_ ?_ Ce le_rfl
  · unfold rG KG hG
    rw [Fm.L_eps]
  · unfold hG
    rw [Fm.L_eps]
  · rw [Fm.L_x x i hx1]
    exact hx3
end Formalism.MainNotions.G.TopChoiceBounds
