-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_tile
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:14.917128+00:00
-- url     : https://prove2.me/submissions/fcb75b43-5814-4582-8280-390f9bf6d3e3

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
import Theorems.hex_23.hex_31.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_iso
import Theorems.hex_ab.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_sub
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_hyps
import Theorems.hex_ba.hex_3f.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_gap
import Theorems.hex_da.hex_73.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_tile_end
import Theorems.hex_3e.hex_e8.Thm_Formalism_G0_Top_markedRun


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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {n' : ℕ} {TT : Finset (Fin n')} {r L₁ L₂ u M₀ G' N₁ : ℕ}
    (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) : MarkedTileMaxima n' (TT.map Fin.valEmbedding) r u := by
  obtain ⟨c0, _, _, _⟩ := bc_hyps h
  intro s hs hm
  obtain ⟨f, hf, himg, hev, hgap, hbd⟩ := Formalism.G0.Top.markedRun (TT.map Fin.valEmbedding) r u s c0 hm
  refine ⟨f, ⟨hf, himg⟩, hev, hgap, hbd, ?_⟩
  intro i y hy hne
  have hyn : y < n' := Finset.mem_range.mp (bc_sub TT hy)
  have hend := bc_tile_end hs
  obtain ⟨b1, b2⟩ := hbd i
  refine bc_iso hyn (by omega) (by omega) ?_
  by_cases hin : y ∈ Finset.Ico (s * ((6 * r + 1) * u)) ((s + 1) * ((6 * r + 1) * u))
  · have : y ∈ Finset.univ.image f := himg ▸ Finset.mem_inter.mpr ⟨hy, hin⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp this
    rcases lt_trichotomy k i with hk | hk | hk
    · exact Or.inl (bc_gap hf hgap hk)
    · exact absurd (by rw [hk]) hne
    · exact Or.inr (bc_gap hf hgap hk)
  · rw [Finset.mem_Ico] at hin
    omega
end Formalism.MainNotions.G.TopChoiceBounds
