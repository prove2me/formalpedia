-- Prove2me | solution 1 for IxMeans.MeansPack.sum_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:28:30.032582+00:00
-- url     : https://prove2.me/submissions/5cab0478-5a44-4669-82d5-7472965bf8ce

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
namespace IxMeans.MeansPack
theorem _root_.solution : ∑ p ∈ P.Sp, P.e p * Real.log p = ∑ p ∈ P.e.support, P.e p * Real.log p := by
  symm
  apply Finset.sum_subset (fun p hp => Finset.mem_union_left _ hp)
  intro p _ hp
  have : P.e p = 0 := by
    by_contra hne
    exact hp (Finsupp.mem_support_iff.mpr hne)
  rw [this, zero_mul]
end IxMeans.MeansPack
