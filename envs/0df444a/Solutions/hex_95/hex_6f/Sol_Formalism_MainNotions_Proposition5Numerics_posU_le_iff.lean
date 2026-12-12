-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.posU_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:10:07.682612+00:00
-- url     : https://prove2.me/submissions/fd4ed275-6b05-4f14-9688-1b6a1ffa89e5

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
import Definitions.hex_ff.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ImportsAlt
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
theorem solution (hV : Fr.Valid L₁ N₁) (j : ℤ) (a b : ℕ) (ha : a < (Fr.LLset j).card + r)
    (hb : b < (Fr.LLset j).card + r) :
    posU Fr (Fr.LLset j).card j a ≤ posU Fr (Fr.LLset j).card j b ↔ a ≤ b := by
  obtain ⟨_, _, hmono, _, _, _, hLL, _⟩ := hV
  have h1 : ∀ i k : ℕ, i < k → k < r → Fr.fr j i < Fr.fr j k := by
    intro i k hik hk
    induction k with
    | zero => omega
    | succ k ih =>
      have hk' : k < r := by omega
      have := hmono j k (by omega)
      rcases Nat.lt_or_ge i k with h | h
      · exact lt_trans (ih h hk') this
      · have : i = k := by omega
        subst this; exact ‹Fr.fr j i < Fr.fr j (i+1)›
  have hlen : ((Fr.LLset j).sort (· ≤ ·)).length = (Fr.LLset j).card := Finset.length_sort _
  have h2 : ∀ a < (Fr.LLset j).card, llPos Fr j a ∈ Fr.LLset j := by
    intro a ha
    unfold llPos
    have : a < ((Fr.LLset j).sort (· ≤ ·)).length := by omega
    rw [List.getD_eq_getElem _ _ this]
    exact (Finset.mem_sort _).1 (List.getElem_mem this)
  have h3 : ∀ x ∈ Fr.LLset j, x < Fr.fr j 0 := by
    intro x hx
    unfold Frames.LLset at hx
    exact (Finset.mem_Ioo.1 (Finset.mem_filter.1 hx).1).2
  have h4 : ∀ a b : ℕ, a < b → b < (Fr.LLset j).card → llPos Fr j a < llPos Fr j b := by
    intro a b hab hb
    unfold llPos
    have hb' : b < ((Fr.LLset j).sort (· ≤ ·)).length := by omega
    have ha' : a < ((Fr.LLset j).sort (· ≤ ·)).length := by omega
    rw [List.getD_eq_getElem _ _ hb', List.getD_eq_getElem _ _ ha']
    have hs := (Finset.sortedLT_sort (Fr.LLset j)).pairwise
    have := hs.rel_get_of_lt (a := ⟨a, ha'⟩) (b := ⟨b, hb'⟩) hab
    simpa using this
  have key : ∀ a b : ℕ, a < b → b < (Fr.LLset j).card + r →
      posU Fr (Fr.LLset j).card j a < posU Fr (Fr.LLset j).card j b := by
    intro a b hab hb
    unfold posU
    by_cases hbn : b < (Fr.LLset j).card
    · rw [if_pos hbn, if_pos (by omega)]
      exact h4 a b hab hbn
    · rw [if_neg hbn]
      by_cases han : a < (Fr.LLset j).card
      · rw [if_pos han]
        have := h3 _ (h2 a han)
        have h5 : Fr.fr j 0 ≤ Fr.fr j (b - (Fr.LLset j).card) := by
          rcases Nat.eq_zero_or_pos (b - (Fr.LLset j).card) with h | h
          · rw [h]
          · exact (h1 0 _ h (by omega)).le
        omega
      · rw [if_neg han]
        exact h1 _ _ (by omega) (by omega)
  constructor
  · intro h
    by_contra hc
    have := key b a (by omega) ha
    omega
  · intro h
    rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; exact le_rfl
    · exact (key a b h hb).le
