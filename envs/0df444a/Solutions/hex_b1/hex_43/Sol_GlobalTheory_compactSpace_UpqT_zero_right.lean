-- Prove2me | solution 1 for GlobalTheory.compactSpace_UpqT_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:58:15.60178+00:00
-- url     : https://prove2.me/submissions/01c61b44-f70c-478c-9a18-04a2e0f4f521

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_11.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqDefiniteCompact
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Theorems.hex_17.hex_02.Thm_GlobalTheory_compactSpace_UpqT_definite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ N : ℕ, CompactSpace (UpqT N 0) :=
  fun N => (GlobalTheory.compactSpace_UpqT_definite N).1
end GlobalTheory
