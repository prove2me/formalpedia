-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlLowest.any_word_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:30:46.097532+00:00
-- url     : https://prove2.me/submissions/0fa51c0a-8041-4726-bbcc-4f2b9ee824f7

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
import Theorems.hex_1b.hex_fd.Thm_GlobalTheory_CompanionTheory_GlLowest_phi_mem
import Theorems.hex_f1.hex_3a.Thm_GlobalTheory_CompanionTheory_GlLowest_letter_stable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlLowest
open PositivityTheory.RgDs PositivityTheory.RgDs.K ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {L : Fin n → Fin n → Module.End ℂ M} {Φ : M}
namespace GlobalTheory.CompanionTheory.GlLowest
theorem _root_.solution (hL : IsGlRep L) {μ : Fin n → ℝ} (hd : ∀ a, L a a Φ = (μ a : ℂ) • Φ)
    (hlow : ∀ a b, b < a → L a b Φ = 0) (w : List (Fin n × Fin n)) :
    lword L w Φ ∈ raiseSpan L Φ := by
  induction w with
  | nil => exact phi_mem
  | cons p w ih => exact letter_stable hL hd hlow p.1 p.2 _ ih
end GlobalTheory.CompanionTheory.GlLowest
