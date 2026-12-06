-- Prove2me | solution 2 for GlobalTheory.LevelIndexCompare.indexAtLevel_iff_outerClauses_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:14.374717+00:00
-- url     : https://prove2.me/submissions/82a0614d-c0e3-4792-ab9c-6ab174399256

import Mathlib
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Theorems.hex_52.hex_b1.Thm_GlobalTheory_LevelIndexCompare_indexAtLevel_iff
import Theorems.hex_e7.hex_ed.Thm_GlobalTheory_LevelIndexCompare_outerClauses_of_indexAtLevel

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
theorem _root_.solution (hS : product_first_zeroth_parts.HidaSetting D u) :
    IndexAtLevel D u ↔ OuterClauses D u ∧ TopsStable D u ∧
      ∀ w, product_first_zeroth_parts.OverT D u w → ∀ l : ℕ, product_first_zeroth_parts.len D u w (product_first_zeroth_parts.Sram D u w) (product_first_zeroth_parts.Nlam D u w) = l →
        (l : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * boundFine_vp D u w := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (indexAtLevel_iff D u).1 h
    refine ⟨outerClauses_of_indexAtLevel D u hS h, h1, fun w hw l hl => ?_⟩
    obtain ⟨-, l', hl', h3⟩ := h2 w hw
    have : l = l' := by exact_mod_cast (hl.symm.trans hl' : (l : ℕ∞) = l')
    exact this ▸ h3
  · rintro ⟨h1, h2, h3⟩
    refine (indexAtLevel_iff D u).2 ⟨h2, fun w hw => ?_⟩
    obtain ⟨h4, l, hl, -⟩ := h1 w hw
    exact ⟨h4, l, hl, h3 w hw l hl⟩
end GlobalTheory.LevelIndexCompare
