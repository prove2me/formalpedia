-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:23:46.637193+00:00
-- url     : https://prove2.me/submissions/832cabc3-f7bd-4b16-85cf-65328a7874da

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution (f : Fin N → ℕ) (hf : Monotone f) (h : ∃ x y, f x ≠ f y) :
    ∃ a, 0 < a ∧ a < N ∧ ∀ i j : Fin N, (i : ℕ) < a → a ≤ (j : ℕ) → f i < f j := by
  classical
  obtain ⟨x, y, hxy⟩ := h
  have hN : 0 < N := x.pos
  have hex : ∃ m, ∃ hm : m < N, f ⟨m, hm⟩ ≠ f ⟨0, hN⟩ := by
    by_contra hcon
    push Not at hcon
    exact hxy ((hcon x x.2).trans (hcon y y.2).symm)
  obtain ⟨hm, hne⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, hm, fun i j hi hj => ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · exact absurd (congrArg f (Fin.ext h0 : (⟨Nat.find hex, hm⟩ : Fin N) = ⟨0, hN⟩)) hne
    · exact h0
  · have h1 : f i = f ⟨0, hN⟩ := by
      by_contra hc
      exact Nat.find_min hex hi ⟨i.2, hc⟩
    have h2 : f ⟨Nat.find hex, hm⟩ ≤ f j := hf (show (⟨Nat.find hex, hm⟩ : Fin N) ≤ j from hj)
    have h3 : f ⟨0, hN⟩ ≤ f ⟨Nat.find hex, hm⟩ :=
      hf (show (⟨0, hN⟩ : Fin N) ≤ ⟨Nat.find hex, hm⟩ from Nat.zero_le _)
    rw [h1]
    exact lt_of_lt_of_le (lt_of_le_of_ne h3 (Ne.symm hne)) h2
end DiscreteGroups.sglob.DzLc
