-- Prove2me | solution 1 for Formalism.ExponentWindows.E.JumpSetWindowBounds.primWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:10.015293+00:00
-- url     : https://prove2.me/submissions/c2d2af65-6b2b-48f9-bfde-14fc4a49386d

import Mathlib
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_6e.hex_68.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_PolynomialEvaluationValuation
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Definitions.hex_a7.hex_bb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFinal
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.JumpSetWindowBounds
open PowerSeries
namespace Formalism.ExponentWindows.E.JumpSetWindowBounds
theorem _root_.solution {ℓ ell a₀ : ℕ} {b : ℕ → ℕ} {kind : ℕ → Kind} (h : TextWord ℓ ell a₀ b kind) :
    PrimWord ℓ ell a₀ b kind := by
  obtain ⟨⟨t₀, t₁, ht⟩, hw⟩ := h
  by_cases hd : ∀ s < ell, kind s ≠ Kind.down
  · exact Or.inl hd
  simp only [not_forall, not_not] at hd
  obtain ⟨sd, hsd, hkd⟩ := hd
  have hso : ∃ so, ∀ s < ell, s ≠ sd → s ≠ so → kind s = Kind.thin := by
    by_cases h0 : sd = t₀
    · exact ⟨t₁, fun s hs h1 h2 => ht s hs (h0 ▸ h1) h2⟩
    · by_cases h1 : sd = t₁
      · exact ⟨t₀, fun s hs h2 h3 => ht s hs h3 (h1 ▸ h2)⟩
      · exact absurd (ht sd hsd h0 h1) (by rw [hkd]; decide)
  obtain ⟨so, hso⟩ := hso
  by_cases hthin : so < ell ∧ so ≠ sd ∧ kind so ≠ Kind.thin
  · obtain ⟨h1, h2, h3⟩ := hthin
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · cases hk : kind so with
      | thin => exact absurd hk h3
      | up =>
        exact Or.inr (Or.inr (Or.inl ⟨so, sd, hlt, hsd, hkd, hk, fun s hs a b => hso s hs b a,
          (hw so sd hlt hsd).1 hkd hk⟩))
      | down =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨so, sd, hlt, hsd, hkd, hk,
          fun s hs a b => hso s hs b a⟩)))
    · cases hk : kind so with
      | thin => exact absurd hk h3
      | up =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨sd, so, hgt, h1, hk, hkd, hso,
          ((hw sd so hgt h1).2 hk hkd).1, ((hw sd so hgt h1).2 hk hkd).2⟩)))
      | down =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sd, so, hgt, h1, hk, hkd, hso⟩)))
  · refine Or.inr (Or.inl ⟨sd, hsd, hkd, fun s hs hne => ?_⟩)
    by_cases hs' : s = so
    · subst hs'
      by_contra hk
      exact hthin ⟨hs, hne, hk⟩
    · exact hso s hs hne hs'
end Formalism.ExponentWindows.E.JumpSetWindowBounds
