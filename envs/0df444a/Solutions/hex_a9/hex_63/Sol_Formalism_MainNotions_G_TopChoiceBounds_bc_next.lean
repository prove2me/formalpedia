-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:37:13.397624+00:00
-- url     : https://prove2.me/submissions/6024c074-769f-4f43-980c-dd4835bb7046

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
import Theorems.hex_ab.hex_12.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_sub
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_hyps
import Theorems.hex_75.hex_01.Thm_Formalism_GrowthSums_Top_nextEvenTop
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
theorem _root_.solution {n' : ℕ} {TT : Finset (Fin n')} {r L₁ L₂ u M₀ G' N₁ : ℕ} (hr : 1 ≤ r)
    (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) : ConsecutiveMaximaClose n' (TT.map Fin.valEmbedding) G' N₁ := by
  classical
  obtain ⟨c0, c1, c2, c3⟩ := bc_hyps h
  have hg := h.2.2.2.2
  intro y hy _
  have hyn : y < n' := Finset.mem_range.mp (bc_sub TT hy)
  obtain ⟨Dd, hD, hT, hE⟩ := Formalism.GrowthSums.Top.nextEvenTop n' (TT.map Fin.valEmbedding) L₂ (r - 1) r u M₀ G' N₁ hr c0 c1 c2
    (bc_sub TT) hg y hyn
  obtain ⟨hD1, hD2⟩ := Finset.mem_Icc.mp hD
  have hex : ∃ d, 1 ≤ d ∧ (y + d) % n' ∈ TT.map Fin.valEmbedding ∧ Even ((y + d) % n') := ⟨Dd, hD1, hT, hE⟩
  obtain ⟨m1, m2, m3⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ Dd := Nat.find_min' hex ⟨hD1, hT, hE⟩
  refine ⟨Nat.find hex, m1, by omega, m2, m3, ?_, ?_⟩
  · intro d' h1 h2 h3 h4
    exact Nat.find_min hex h2 ⟨h1, h3, h4⟩
  · have hn0 : 0 < n' := by omega
    refine le_trans (Finset.card_le_card ?_) (hg.2.2 ((y + 1) % n') (Nat.mod_lt _ hn0))
    apply Finset.inter_subset_inter_left
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j1, j2⟩ := Finset.mem_Ioo.mp hj
    unfold Formalism.G0.window
    refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.mod_add_mod]
    congr 1
    omega
end Formalism.MainNotions.G.TopChoiceBounds
