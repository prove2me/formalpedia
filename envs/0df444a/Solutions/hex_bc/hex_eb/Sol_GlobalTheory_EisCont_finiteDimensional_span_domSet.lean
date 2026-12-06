-- Prove2me | solution 1 for GlobalTheory.EisCont.finiteDimensional_span_domSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:39.148718+00:00
-- url     : https://prove2.me/submissions/2a003bea-7294-4879-b1df-d0615281fb74

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Theorems.hex_47.hex_4e.Thm_GlobalTheory_EisCont_span_domSet_le
import Theorems.hex_c9.hex_87.Thm_GlobalTheory_EisCont_range_transComb_le
import Theorems.hex_51.hex_9e.Thm_GlobalTheory_EisCont_evalForm_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective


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
theorem _root_.solution : ∀ (G : Type) [Group G] (P K : Subgroup G) (δ : P →* ℝ≥0) (χ : P →* Circle)
    (t : ℂ) (φ : G → ℂ), (∀ g : G, ∃ p : P, ∃ k ∈ K, g = p * k) → IsKFinite K φ →
    FiniteDimensional ℂ (Submodule.span ℂ (domSet δ K χ t φ)) := by
  intro G _ P K δ χ t φ hPK hφ
  haveI : FiniteDimensional ℂ (kSpan K φ) := hφ
  have : FiniteDimensional ℂ (LinearMap.range (transComb K φ)) :=
    Submodule.finiteDimensional_of_le (range_transComb_le K φ)
  have : FiniteDimensional ℂ ((K →₀ ℂ) ⧸ LinearMap.ker (transComb K φ)) :=
    LinearEquiv.finiteDimensional (transComb K φ).quotKerEquivRange.symm
  have : FiniteDimensional ℂ (domSub δ K χ t φ) :=
    Module.Finite.of_injective _ (evalForm_injective δ K χ t φ hPK)
  exact Submodule.finiteDimensional_of_le (span_domSet_le δ K χ t φ)
end GlobalTheory.EisCont
