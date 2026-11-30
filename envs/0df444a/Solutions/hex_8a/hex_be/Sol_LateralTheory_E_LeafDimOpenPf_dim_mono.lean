-- Prove2me | solution 1 for LateralTheory.E.LeafDimOpenPf.dim_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:02.697219+00:00
-- url     : https://prove2.me/submissions/fab02264-13f8-43b7-aa3b-0359c7372197

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_31.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafDimOpenPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory LateralTheory.E.E4 Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafDimOpenPf
namespace LateralTheory.E.LeafDimOpenPf
theorem _root_.solution {X : Type*} [TopologicalSpace X] {S T : Set X} (h : S ⊆ T) :
    topologicalKrullDim S ≤ topologicalKrullDim T :=
  (IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le
end LateralTheory.E.LeafDimOpenPf
