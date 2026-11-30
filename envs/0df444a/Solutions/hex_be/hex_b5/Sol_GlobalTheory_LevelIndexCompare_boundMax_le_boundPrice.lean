-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.boundMax_le_boundPrice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:26:27.156658+00:00
-- url     : https://prove2.me/submissions/d4a0219f-1c80-4979-a2b8-33032de360c7

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_LevelIndexCompare_natAbs_bTop_le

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
theorem _root_.solution (w : D.what₂.places.Pl) : boundMax_vp D u w ≤ boundPrice_vp D u w := by
  unfold boundMax_vp boundPrice_vp
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
  have h1 : (D.fm u).bTop ((D.fm u).tauOf w v) ≤ (Wtau D u ((D.fm u).tauOf w v) : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast natAbs_bTop_le D u _)
  have h2 : ((D.fm u).bTop ((D.fm u).tauOf w v) : ℝ) ≤ (Wtau D u ((D.fm u).tauOf w v) : ℝ) := by exact_mod_cast h1
  linarith
end GlobalTheory.LevelIndexCompare
