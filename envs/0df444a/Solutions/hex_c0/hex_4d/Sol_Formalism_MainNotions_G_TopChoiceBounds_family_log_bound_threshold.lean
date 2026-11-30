-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_log_bound_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:40.071504+00:00
-- url     : https://prove2.me/submissions/f45b6b7a-d236-4a7a-8196-13df5cdac584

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
import Theorems.hex_54.hex_3a.Thm_Formalism_MainNotions_G_TopChoiceBounds_master_orbit_lemma_holds
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos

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
theorem _root_.solution (eps : ℝ) : ∃ C₀ : ℝ, ∀ Fm : FamP eps, C₀ ≤ Fm.GK.CN → CornerGLContinuity.FamilyWindowLogBound Fm := by
  by_cases hne : Nonempty (FamP eps)
  · obtain ⟨Fm0⟩ := hne
    have he := family_eps_pos Fm0
    obtain ⟨i0⟩ := Fm0.Ix_zero
    obtain ⟨Ce, hCe, hC⟩ := (master_orbit_lemma_holds (Fm0.D 0 i0)).2.1 (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (2 + 8 * eps)
      (by omega) (by positivity)
    refine ⟨Ce, fun Fm hCN => ⟨max 3 (Fm.x1 + 1), fun x hx i => ?_⟩⟩
    have a4 : 3 ≤ x := le_trans (le_max_left _ _) hx
    have a5 : Fm.x1 < x := by
      have := le_trans (le_max_right _ _) hx
      linarith
    have hLx := Fm.L_x x i a5
    have hLe := Fm.L_eps x i
    have hde0 : 0 < x ^ (-(eps / 8)) := Real.rpow_pos_of_pos (by linarith) _
    have hde1 : x ^ (-(eps / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    obtain ⟨_, hN1, _, _⟩ := hC _ x hde0 hde1 a4
    unfold CornerGLContinuity.WindowLogBound CbLarge N1 rG KG Formalism.MainNotions.G.hG Scale.delta1
    rw [hLx, hLe]
    exact le_trans hN1 (mul_le_mul_of_nonneg_right hCN (Real.log_nonneg (by linarith)))
  · exact ⟨0, fun Fm => absurd ⟨Fm⟩ hne⟩
end Formalism.MainNotions.G.TopChoiceBounds
