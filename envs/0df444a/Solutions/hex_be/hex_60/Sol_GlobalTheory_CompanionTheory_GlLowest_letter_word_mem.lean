-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlLowest.letter_word_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:18:06.352259+00:00
-- url     : https://prove2.me/submissions/8d5c8945-fba5-455d-9d79-155f432e11a0

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_CompanionTheory_GlLowest_lword_cons
import Theorems.hex_17.hex_08.Thm_GlobalTheory_CompanionTheory_GlLowest_isRaising_nil
import Theorems.hex_2d.hex_02.Thm_GlobalTheory_CompanionTheory_GlLowest_isRaising_cons
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_CompanionTheory_GlLowest_word_mem
import Theorems.hex_1b.hex_fd.Thm_GlobalTheory_CompanionTheory_GlLowest_phi_mem
import Theorems.hex_21.hex_7f.Thm_GlobalTheory_CompanionTheory_GlLowest_raise_stable
import Theorems.hex_f8.hex_af.Thm_GlobalTheory_CompanionTheory_GlLowest_gl_apply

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
    (hlow : ∀ a b, b < a → L a b Φ = 0) :
    ∀ r : List (Fin n × Fin n), IsRaising r → ∀ a b, L a b (lword L r Φ) ∈ raiseSpan L Φ := by
  intro r
  induction r with
  | nil =>
    intro _ a b
    have h1 : lword L ([] : List (Fin n × Fin n)) Φ = Φ := rfl
    rw [h1]
    rcases lt_trichotomy a b with h | h | h
    · exact word_mem (r := [(a, b)]) (isRaising_cons h isRaising_nil)
    · subst h
      rw [hd a]
      exact Submodule.smul_mem _ _ phi_mem
    · rw [hlow a b h]; exact Submodule.zero_mem _
  | cons p r ih =>
    intro hr a b
    have hr' : IsRaising r := fun q hq => hr q (List.mem_cons_of_mem _ hq)
    have hp : p.1 < p.2 := hr p List.mem_cons_self
    rw [lword_cons, gl_apply hL]
    refine Submodule.add_mem _ (raise_stable hp _ (ih hr' a b)) (Submodule.sub_mem _ ?_ ?_)
    · split_ifs
      · exact ih hr' a p.2
      · exact Submodule.zero_mem _
    · split_ifs
      · exact ih hr' p.1 b
      · exact Submodule.zero_mem _
end GlobalTheory.CompanionTheory.GlLowest
