-- Prove2me | solution 1 for GlobalTheory.EisCont.span_domSet_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:57:22.386771+00:00
-- url     : https://prove2.me/submissions/e8253649-f6a8-4128-8111-ee2fea913055

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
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
theorem solution {G : Type} [Group G] {P : Subgroup G} (δ : P →* ℝ≥0) (K : Subgroup G) (χ : P →* Circle)
    (t : ℂ) (φ : G → ℂ) : Submodule.span ℂ (domSet δ K χ t φ) ≤ domSub δ K χ t φ := by
  exact Submodule.span_le.2 fun _ h => h
