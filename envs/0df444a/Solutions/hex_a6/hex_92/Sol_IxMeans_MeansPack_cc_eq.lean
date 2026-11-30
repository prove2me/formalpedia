-- Prove2me | solution 1 for IxMeans.MeansPack.cc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:46:19.948118+00:00
-- url     : https://prove2.me/submissions/e76cd03f-45ad-4102-9de3-7d1fa526c84b

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Theorems.hex_68.hex_f3.Thm_IxMeans_MeansPack_sum_e
import Theorems.hex_3e.hex_5a.Thm_IxMeans_MeansPack_sum_a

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
theorem _root_.solution : P.cc = ∑ p ∈ P.e.support, P.e p * Real.log p +
    (P.Up + P.Pa) * ∑ p ∈ P.SB, (P.cpp p + C7 * P.vdd p) * Real.log p + P.cinf := by
  rw [← P.sum_e, ← P.sum_a, ← Finset.sum_add_distrib]
  unfold cc
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring
end IxMeans.MeansPack
