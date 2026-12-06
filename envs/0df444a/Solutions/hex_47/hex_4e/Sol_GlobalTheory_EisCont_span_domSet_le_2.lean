-- Prove2me | solution 2 for GlobalTheory.EisCont.span_domSet_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T17:46:45.868998+00:00
-- url     : https://prove2.me/submissions/90b803e4-6c74-4b31-bc73-935ea2aea304

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.EisCont
namespace GlobalTheory.EisCont
theorem _root_.solution {G : Type} [Group G] {P : Subgroup G} (δ : P →* ℝ≥0) (K : Subgroup G) (χ : P →* Circle)
    (t : ℂ) (φ : G → ℂ) : Submodule.span ℂ (domSet δ K χ t φ) ≤ domSub δ K χ t φ :=
  Submodule.span_le.2 fun _ h => h
end GlobalTheory.EisCont
