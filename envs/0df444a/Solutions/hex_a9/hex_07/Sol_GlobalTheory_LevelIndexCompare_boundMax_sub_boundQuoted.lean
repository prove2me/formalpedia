-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.boundMax_sub_boundQuoted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:01:48.954279+00:00
-- url     : https://prove2.me/submissions/dd262aab-519c-4f0e-a59d-f42a012b0206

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
theorem _root_.solution (w : D.what₂.places.Pl) :
    boundMax_vp D u w - boundQuoted_vp D u w = (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w,
      ((product_first_zeroth_parts.amax D u : ℝ) - ((D.fm u).aTop ((D.fm u).tauOf w v) : ℝ)) / D.R.k := by
  unfold boundMax_vp boundQuoted_vp topSize
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring
end GlobalTheory.LevelIndexCompare
