-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlLowest.lowAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:40:43.349185+00:00
-- url     : https://prove2.me/submissions/23a20182-a861-40ba-898f-cd851fb1aaf3

import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_85.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowDegreeAlgebraFacts
import Theorems.hex_6f.hex_d3.Thm_GlobalTheory_CompanionTheory_GlLowest_any_word_mem
import Theorems.hex_63.hex_61.Thm_GlobalTheory_CompanionTheory_GlLowest_inCone_add_wt
import Theorems.hex_60.hex_bb.Thm_GlobalTheory_CompanionTheory_GlLowest_eq_nil_of_wt_eq_zero
import Theorems.hex_de.hex_6a.Thm_GlobalTheory_CompanionTheory_GlLowest_mem_span_of_weight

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
theorem _root_.solution : LowAlg := by
  intro n M _ _ L μ η Φ x hL hd hlow hx hη h0
  have hle : Submodule.span ℂ (Set.range fun w : List (Fin n × Fin n) => lword L w Φ) ≤ raiseSpan L Φ := by
    refine Submodule.span_le.2 ?_
    rintro y ⟨w, rfl⟩
    exact any_word_mem hL hd hlow w
  have hx1 := mem_span_of_weight hL hd (hle hx) hη
  constructor
  · have hne : ({y | ∃ r, IsRaising r ∧ μ + wt r = η ∧ y = lword L r Φ} : Set M).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hx1
      exact h0 hx1
    obtain ⟨y, r, hr, he, -⟩ := hne
    rw [← he]
    exact inCone_add_wt μ r hr
  · intro hμ
    have hsub : Submodule.span ℂ {y | ∃ r, IsRaising r ∧ μ + wt r = η ∧ y = lword L r Φ} ≤
        Submodule.span ℂ {Φ} := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨r, hr, he, rfl⟩
      have hw : wt r = 0 := by
        rw [hμ] at he
        exact add_eq_left.mp he
      have hnil := eq_nil_of_wt_eq_zero hr hw
      subst hnil
      exact Submodule.subset_span rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub hx1)
    exact ⟨c, hc.symm⟩
end GlobalTheory.CompanionTheory.GlLowest
