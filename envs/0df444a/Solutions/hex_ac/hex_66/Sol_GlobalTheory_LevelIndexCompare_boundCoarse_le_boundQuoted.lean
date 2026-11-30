-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.boundCoarse_le_boundQuoted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:28.228228+00:00
-- url     : https://prove2.me/submissions/c2e74b53-1279-478e-9122-43a47f9efb8e

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_LevelIndexCompare_tauOf_mem_tops
import Theorems.hex_f8.hex_1f.Thm_GlobalTheory_LevelIndexCompare_boundQuoted_sub_boundCoarse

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
theorem _root_.solution (hb : ∀ τ ∈ topsOf D.host D.eTau, 0 ≤ (D.fm u).bTop τ)
    (w : D.what₂.places.Pl) : boundCoarse_vp D u w ≤ boundQuoted_vp D u w := by
  rw [← sub_nonneg, boundQuoted_sub_boundCoarse]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => ?_)
  have : (0 : ℝ) ≤ ((D.fm u).bTop ((D.fm u).tauOf w v) : ℝ) := by exact_mod_cast hb _ (tauOf_mem_tops hv)
  linarith
end GlobalTheory.LevelIndexCompare
