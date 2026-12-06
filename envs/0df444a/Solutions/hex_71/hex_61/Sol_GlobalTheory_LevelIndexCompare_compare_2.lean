-- Prove2me | solution 2 for GlobalTheory.LevelIndexCompare.compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:11.743251+00:00
-- url     : https://prove2.me/submissions/e3431381-27d3-47d3-a5c3-fd12ab3638d1

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_b2.hex_ee.Thm_GlobalTheory_LevelIndexCompare_aux_iff_lattice_length_bound_and_kernel_clause
import Theorems.hex_ba.hex_69.Thm_GlobalTheory_LevelIndexCompare_outerClauses_iff
import Theorems.hex_ea.hex_4a.Thm_GlobalTheory_LevelIndexCompare_indexAtLevelQuoted_iff
import Theorems.hex_52.hex_b1.Thm_GlobalTheory_LevelIndexCompare_indexAtLevel_iff
import Theorems.hex_67.hex_e9.Thm_GlobalTheory_LevelIndexCompare_boundQuoted_le_boundMax
import Theorems.hex_ac.hex_66.Thm_GlobalTheory_LevelIndexCompare_boundCoarse_le_boundQuoted
import Theorems.hex_be.hex_b5.Thm_GlobalTheory_LevelIndexCompare_boundMax_le_boundPrice
import Theorems.hex_2c.hex_e8.Thm_GlobalTheory_LevelIndexCompare_tops_stable_of_level_index
import Theorems.hex_e7.hex_ed.Thm_GlobalTheory_LevelIndexCompare_outerClauses_of_indexAtLevel
import Theorems.hex_1c.hex_af.Thm_P2M_GlobalTheory_LevelIndexCompare_outerClauses_of_indexAtLevel__695992ce8d42
import Theorems.hex_55.hex_77.Thm_GlobalTheory_LevelIndexCompare_indexAtLevelQuoted_iff_outerClauses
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
theorem _root_.solution :
    (∀ C, product_first_zeroth_parts.Conclusion5 D u C ↔ IndexWith D u (boundMax_vp D u) ∧ MiddleClause D u C) ∧
    (OuterClauses D u ↔ IndexWith D u (boundMax_vp D u)) ∧
    (IndexAtLevelKnown D u ↔ IndexWith D u (boundQuoted_vp D u)) ∧
    (IndexAtLevel D u ↔ TopsStable D u ∧ IndexWith D u (boundFine_vp D u)) ∧
    (product_first_zeroth_parts.Conclusion1 D u → TopsStable D u) ∧
    (∀ w, boundFine_vp D u w ≤ boundCoarse_vp D u w ∧
      (product_first_zeroth_parts.HidaSetting D u → boundCoarse_vp D u w ≤ boundQuoted_vp D u w) ∧
      boundQuoted_vp D u w ≤ boundMax_vp D u w ∧ boundMax_vp D u w ≤ boundPrice_vp D u w) ∧
    (product_first_zeroth_parts.HidaSetting D u → IndexAtLevel D u → OuterClauses D u) ∧
    (IndexAtLevelKnown D u → OuterClauses D u) ∧
    ((∀ τ ∈ topsOf D.host D.eTau, (D.fm u).aTop τ = product_first_zeroth_parts.amax D u) →
      (IndexAtLevelKnown D u ↔ OuterClauses D u)) :=
  ⟨fun C => by rw [aux_iff_lattice_length_bound_and_kernel_clause, outerClauses_iff], outerClauses_iff D u, indexAtLevelQuoted_iff D u, indexAtLevel_iff D u,
    tops_stable_of_level_index D u,
    fun w => ⟨boundFine_le_boundCoarse D u w, fun hS => boundCoarse_le_boundQuoted D u hS.2.2 w,
      boundQuoted_le_boundMax D u w, boundMax_le_boundPrice D u w⟩,
    outerClauses_of_indexAtLevel D u, outerClauses_of_indexAtLevel₂ D u, indexAtLevelQuoted_iff_outerClauses D u⟩
end GlobalTheory.LevelIndexCompare
