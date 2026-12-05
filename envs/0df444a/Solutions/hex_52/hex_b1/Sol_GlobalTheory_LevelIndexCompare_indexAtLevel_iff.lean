-- Prove2me | solution 1 for GlobalTheory.LevelIndexCompare.indexAtLevel_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:13.337845+00:00
-- url     : https://prove2.me/submissions/6b5efa44-c822-47e1-a50d-c6f62511cc2b

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_ca.hex_8a.Thm_GlobalTheory_LevelIndexCompare_exists_isScaledU_iff
import Theorems.hex_a9.hex_0b.Thm_GlobalTheory_LevelIndexCompare_index_eq_sum_val_det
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
theorem _root_.solution : IndexAtLevel D u ↔ TopsStable D u ∧ IndexWith D u (boundFine_vp D u) := by
  classical
  constructor
  · intro h
    refine ⟨fun w hw v hv => ?_, fun w hw => ?_⟩
    · obtain ⟨-, g, n, l, hg, -⟩ := h w hw
      exact (exists_isScaledU_iff D u w v).1 ⟨g v, (hg v hv).1⟩
    · obtain ⟨h1, g, n, l, -, hl, -, h3, -⟩ := h w hw
      exact ⟨h1, l, hl, h3⟩
  · rintro ⟨hs, h⟩ w hw
    obtain ⟨h1, l, hl, h3⟩ := h w hw
    have hex : ∀ v, ∃ g : Module.End D.what₂.LL (D.fm u).ramSub, v ∈ LT.VVT D u w → IsScaledU D u w v g := by
      intro v
      by_cases hv : v ∈ LT.VVT D u w
      · obtain ⟨g, hg⟩ := (exists_isScaledU_iff D u w v).2 (hs w hw v hv)
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose g hg using hex
    obtain ⟨n, hn, hsum⟩ := index_eq_sum_val_det D u w g hg h1 l hl
    exact ⟨h1, g, n, l, fun v hv => ⟨hg v hv, hn v hv⟩, hl, hsum, h3, boundFine_le_boundCoarse D u w⟩
end GlobalTheory.LevelIndexCompare
