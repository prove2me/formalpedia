-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.boundFine_le_boundMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:41:46.467383+00:00
-- url     : https://prove2.me/submissions/05993a11-ca98-43d8-8db6-053d3087507f

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_67.hex_e9.Thm_GlobalTheory_LevelIndexCompare_boundQuoted_le_boundMax
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_LevelIndexCompare_boundCoarse_le_boundQuoted
import Theorems.hex_dd.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IndexAtLevelRanks_boundFine_le_boundCoarse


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
theorem _root_.solution (hS : product_first_zeroth_parts.HidaSetting D u) (w : D.what₂.places.Pl) :
    boundFine_vp D u w ≤ boundMax_vp D u w :=
  (boundFine_le_boundCoarse D u w).trans
    ((boundCoarse_le_boundQuoted D u hS.2.2 w).trans (boundQuoted_le_boundMax D u w))
end GlobalTheory.LevelIndexCompare
