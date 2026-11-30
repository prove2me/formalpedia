-- Prove2me | solution 1 for GlobalTheory.HTW.pageWord_thickOr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:53:12.374323+00:00
-- url     : https://prove2.me/submissions/66648464-0190-4bef-bee9-527a04460732

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_25.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickIffThickEmbeddingStatement
import Definitions.hex_9e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxSizeAtNonThickPlaceLeAndBoundStatement
import Definitions.hex_a7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickOr
import Theorems.hex_6b.hex_4e.Thm_GlobalTheory_T_maxSizeAtNonThickPlace_le_and_bound
import Theorems.hex_69.hex_fc.Thm_GlobalTheory_T_twistedDualOrbitPageWord_thick_iff_thickEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW
namespace GlobalTheory.HTW
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG),
    Roomy L C → (pageWord L j ε τ φ).ThickOr := by
  intro D L C j ε τ φ hR i
  by_cases h : Thick D.host (letter τ φ i)
  · exact Or.inl ((GlobalTheory.T.twistedDualOrbitPageWord_thick_iff_thickEmbedding L C j ε τ φ hR i).2 h)
  · right
    have h1 := (GlobalTheory.T.maxSizeAtNonThickPlace_le_and_bound L C hR).2 _ j h
    show szT (hcAt D (letter τ φ i)) j (pos ε (letter τ φ i)) ≤ ((wHat D : ℕ) : ℤ)
    unfold szT wHat
    push_cast
    split_ifs <;> omega
end GlobalTheory.HTW
