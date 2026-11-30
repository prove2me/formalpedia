-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.aux_iff_lattice_length_bound_and_kernel_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:17:57.302662+00:00
-- url     : https://prove2.me/submissions/045ed875-524d-4ced-b665-c70a738c2f53

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd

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
theorem _root_.solution (C : ℝ) : product_first_zeroth_parts.Conclusion5 D u C ↔ OuterClauses D u ∧ MiddleClause D u C :=
  ⟨fun h => ⟨fun w hw => ⟨(h w hw).1, (h w hw).2.2⟩, fun w hw => (h w hw).2.1⟩,
    fun h w hw => ⟨(h.1 w hw).1, h.2 w hw, (h.1 w hw).2⟩⟩
end GlobalTheory.LevelIndexCompare
