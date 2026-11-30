-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.boundQuoted_le_boundMax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:30:56.596199+00:00
-- url     : https://prove2.me/submissions/15beafe6-0b06-4bc0-936c-8a6a49c6fc3a

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_76.hex_5a.Thm_GlobalTheory_LevelIndexCompare_tauOf_mem_tops
import Theorems.hex_62.hex_91.Thm_GlobalTheory_LevelIndexCompare_aTop_le_amax
import Theorems.hex_a9.hex_07.Thm_GlobalTheory_LevelIndexCompare_boundMax_sub_boundQuoted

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
theorem _root_.solution (w : D.what₂.places.Pl) : boundQuoted_vp D u w ≤ boundMax_vp D u w := by
  rw [← sub_nonneg, boundMax_sub_boundQuoted]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => div_nonneg (sub_nonneg.2 ?_) (Nat.cast_nonneg _))
  exact_mod_cast aTop_le_amax D u (tauOf_mem_tops hv)
end GlobalTheory.LevelIndexCompare
