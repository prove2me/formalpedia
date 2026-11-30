-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bs_segs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:08.172173+00:00
-- url     : https://prove2.me/submissions/a25dd74c-9150-4103-a3c9-2811902e674a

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
import Theorems.hex_39.hex_89.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_numSeg
import Theorems.hex_7e.hex_88.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_start_mem
import Theorems.hex_64.hex_13.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_fwd_add
import Theorems.hex_7f.hex_af.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_min
import Theorems.hex_f4.hex_51.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_next
import Theorems.hex_75.hex_01.Thm_Formalism_GrowthSums_Top_nextEvenTop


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
variable {n' : ℕ}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (TT : Finset (Fin n')) (r L₁ L₂ u M₀ G' N₁ : ℕ) (hr : 1 ≤ r)
    (h : OrbitRaw n' TT r L₁ L₂ u M₀ G' N₁) :
    (∃ x ∈ TT, IsTypeV x) ∧ 2 ≤ numSeg TT ∧ Formalism.MainNotions.flipOneThree.EvenGapHyp TT G' N₁ := by
  classical
  obtain ⟨c0, c1, c2, c3⟩ := bc_hyps h
  have h3 : 3 * G' ≤ n' := h.2.2.2.1
  have hn0 : 0 < n' := by omega
  obtain ⟨D0, _, hT0, hE0⟩ := Formalism.GrowthSums.Top.nextEvenTop n' (TT.map Fin.valEmbedding) L₂ (r - 1) r u M₀ G' N₁ hr c0 c1 c2
    (bc_sub TT) h.2.2.2.2 0 hn0
  obtain ⟨e1, he1, hv1⟩ := Finset.mem_map.mp hT0
  have hv1' : e1.val = (0 + D0) % n' := hv1
  have hE1 : Even e1.val := by rw [hv1']; exact hE0
  obtain ⟨_, e2, _, _, he2, hE2, hne, _, _⟩ := bs_next hr h e1 he1 hE1
  have h2 : 2 ≤ numSeg TT := by
    rw [bs_numSeg]
    exact Finset.one_lt_card.mpr ⟨e1, Finset.mem_filter.mpr ⟨he1, hE1⟩, e2, Finset.mem_filter.mpr ⟨he2, hE2⟩, hne.symm⟩
  refine ⟨⟨e1, he1, hE1⟩, h2, ?_⟩
  intro j
  obtain ⟨hxT, hxE⟩ := bs_start_mem TT j
  obtain ⟨d, e, _, d2, heT, heE, hne', hcd, hN⟩ := bs_next hr h (segStart TT j) hxT hxE
  obtain ⟨m1, m2⟩ := bs_min TT h2 j e heT heE hne'
  have hG : segG TT j = cdist (segStart TT j) (segNext TT j) := by
    unfold segG
    rw [if_neg (by omega)]
  refine ⟨by omega, ?_⟩
  unfold segS segDists
  rw [Finset.length_sort]
  refine le_trans Finset.card_image_le (le_trans ?_ hN)
  rw [← Finset.card_map Fin.valEmbedding]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hsT, _, s1, s2⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨s, hsT, rfl⟩, ?_⟩
  refine Finset.mem_image.mpr ⟨cdist (segStart TT j) s, Finset.mem_Ioo.mpr ⟨s1, by omega⟩, ?_⟩
  exact bs_fwd_add (segStart TT j).isLt s.isLt
end Formalism.MainNotions.G.TopChoiceBounds
