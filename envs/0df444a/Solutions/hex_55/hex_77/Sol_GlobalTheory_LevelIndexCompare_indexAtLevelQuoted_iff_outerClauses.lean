-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.indexAtLevelQuoted_iff_outerClauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:42:01.817234+00:00
-- url     : https://prove2.me/submissions/58b7589f-84a0-4cc6-b116-713ea12a982b

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_ba.hex_69.Thm_GlobalTheory_LevelIndexCompare_outerClauses_iff
import Theorems.hex_ea.hex_4a.Thm_GlobalTheory_LevelIndexCompare_indexAtLevelQuoted_iff
import Theorems.hex_c4.hex_5b.Thm_GlobalTheory_LevelIndexCompare_boundQuoted_eq_boundMax

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelIndexCompare
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
variable (D : D7) (u : D.what₂.Word)
namespace GlobalTheory.LevelIndexCompare
theorem _root_.solution (h : ∀ τ ∈ topsOf D.host D.eTau, (D.fm u).aTop τ = product_first_zeroth_parts.amax D u) :
    IndexAtLevelKnown D u ↔ OuterClauses D u := by
  rw [outerClauses_iff, indexAtLevelQuoted_iff, funext (boundQuoted_eq_boundMax D u h)]
end GlobalTheory.LevelIndexCompare
