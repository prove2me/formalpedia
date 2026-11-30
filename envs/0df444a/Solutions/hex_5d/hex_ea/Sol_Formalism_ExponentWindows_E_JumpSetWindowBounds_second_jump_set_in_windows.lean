-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.second_jump_set_in_windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:51:26.743417+00:00
-- url     : https://prove2.me/submissions/0006edb2-91d2-4983-abaa-a24654e95a5c

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_ce.hex_4b.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_inWindows3
import Theorems.hex_44.hex_70.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_exponent_window_subset_short
import Theorems.hex_9d.hex_51.Thm_Formalism_ExponentWindows_E_JumpSetWindowBounds_second_window_abs_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {ell g Sz hh : ℕ} {kind : ℕ → Kind} {b : ℕ → ℕ} (hg : g ≤ hh)
    (hb : ∀ s < ell, kind s ≠ Kind.thin → b s + Sz ≤ hh) {t₀ t₁ : ℕ}
    (ht : ∀ s < ell, s ≠ t₀ → s ≠ t₁ → kind s = Kind.thin) :
    InWindows (jumpWindows ell g kind b) 3
      ![-(g : ℤ), st2 (kind t₀) g (b t₀), st2 (kind t₁) g (b t₁)] ![g, g, g] (2 * hh) := by
  apply inWindows3
  intro i hi
  obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 hi
  rw [Finset.mem_range] at hs
  refine ⟨?_, second_window_abs_le hg (hb s hs) his⟩
  rcases exponent_window_subset_short his with h | h
  · exact Or.inl h
  · by_cases h0 : s = t₀
    · subst h0
      exact Or.inr (Or.inl h)
    · by_cases h1 : s = t₁
      · subst h1
        exact Or.inr (Or.inr h)
      · rw [ht s hs h0 h1] at h
        exact Or.inl h
end Formalism.ExponentWindows.E.JumpSetWindowBounds
