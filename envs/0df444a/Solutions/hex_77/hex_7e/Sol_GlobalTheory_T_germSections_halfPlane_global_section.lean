-- Prove2me | solution 1 for GlobalTheory.T.germSections_halfPlane_global_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:33.354989+00:00
-- url     : https://prove2.me/submissions/f3046b4c-aed2-4115-b3c1-e70fa62f68df

import Mathlib
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GermSectionsHalfPlaneGlobalSection
import Mathlib
import Definitions.hex_6b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GermSectionsHalfPlaneGlobalSectionStatement
import Theorems.hex_d3.hex_ad.Thm_GlobalTheory_germSections_halfPlane_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Y : Type) (G : ℂ → (ℂ → Y) → Prop) (T : ℝ), (∀ w s s', s =ᶠ[𝓝 w] s' → G w s → G w s') → (∀ w : ℂ, T < w.im → ∃ s, ∀ᶠ z in 𝓝 w, G z s) → (∀ (U : Set ℂ) (s s' : ℂ → Y), IsOpen U → Convex ℝ U → (∀ z ∈ U, T < z.im) → (∀ z ∈ U, G z s) → (∀ z ∈ U, G z s') → ∀ w ∈ U, s w = s' w → Set.EqOn s s' U) → (∀ (U : Set ℂ) (s s' : ℂ → Y), IsOpen U → Convex ℝ U → (∀ z ∈ U, T < z.im) → (∀ z ∈ U, G z s) → ∀ w ∈ U, G w s' → ∃ s'' : ℂ → Y, (∀ z ∈ U, G z s'') ∧ s'' w = s' w) → ∃ s : ℂ → Y, ∀ w : ℂ, T < w.im → G w s := by
  first | exact @GlobalTheory.germSections_halfPlane_global | exact GlobalTheory.germSections_halfPlane_global | (intros; apply GlobalTheory.germSections_halfPlane_global <;> assumption)
end _root_.GlobalTheory.T
