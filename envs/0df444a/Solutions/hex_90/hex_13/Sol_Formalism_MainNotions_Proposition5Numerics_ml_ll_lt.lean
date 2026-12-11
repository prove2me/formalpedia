-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.ml_ll_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:33:57.191857+00:00
-- url     : https://prove2.me/submissions/0818d0d1-ba94-44e4-b876-25ef1adf1937

import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} {nL : ZMod J → ℕ}
theorem solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (u : ℕ)
    (hu : u < nL j + r) (j' : ZMod J) (l : Fin (nL j')) :
    mlPos Fr nL (ML.ll j' l) ∈ SLt j (posU Fr (nL j) (segZ j) u) ↔ j' = j ∧ l.val < u := by
  have main : ∀ (j : ℤ) (N : ℕ) (hN : N = (Fr.LLset j).card) (a b : ℕ), a < b → b < N + r → posU Fr N j a < posU Fr N j b := by
    intro j N hN
    obtain ⟨h1, hper, hmono, hgap, hfr, hbet, hLL, hcard, hold⟩ := hV
    have hlen : ((Fr.LLset j).sort (· ≤ ·)).length = N := by rw [Finset.length_sort, hN]
    have hsm : ∀ i k, i < k → k < r → Fr.fr j i < Fr.fr j k := by
      intro i k hik hk
      induction k, hik using Nat.le_induction with
      | base => exact hmono j i (by omega)
      | succ k hik ih => exact lt_trans (ih (by omega)) (hmono j k (by omega))
    have hll : ∀ l (hl : l < N), llPos Fr j l = ((Fr.LLset j).sort (· ≤ ·))[l]'(by omega) := by
      intro l hl
      unfold llPos
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show l < ((Fr.LLset j).sort (· ≤ ·)).length by omega)]
    have hllt : ∀ l (hl : l < N), llPos Fr j l < Fr.fr j 0 := by
      intro l hl
      rw [hll l hl]
      have : ((Fr.LLset j).sort (· ≤ ·))[l]'(by omega) ∈ Fr.LLset j := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
      unfold Frames.LLset at this
      rw [Finset.mem_filter, Finset.mem_Ioo] at this
      exact this.1.2
    have hlls : ∀ l k, l < k → k < N → llPos Fr j l < llPos Fr j k := by
      intro l k hlk hk
      rw [hll l (by omega), hll k hk]
      have hs := (Finset.sortedLT_sort (Fr.LLset j)).pairwise
      exact List.pairwise_iff_getElem.mp hs l k (by omega) (by omega) hlk
    have key : ∀ a b, a < b → b < N + r → posU Fr N j a < posU Fr N j b := by
      intro a b hab hb
      unfold posU
      by_cases h1 : a < N
      · by_cases h2 : b < N
        · rw [if_pos h1, if_pos h2]; exact hlls a b hab h2
        · rw [if_pos h1, if_neg h2]
          have hr : 0 < r := by omega
          calc llPos Fr j a < Fr.fr j 0 := hllt a h1
            _ ≤ Fr.fr j (b - N) := by
              rcases Nat.eq_zero_or_pos (b - N) with h | h
              · rw [h]
              · exact le_of_lt (hsm 0 (b-N) h (by omega))
      · have h2 : ¬ b < N := by omega
        rw [if_neg h1, if_neg h2]
        exact hsm _ _ (by omega) (by omega)

    exact key


  have hllp : ∀ j'' (l : Fin (nL j'')), llPos Fr (segZ j'') l.val = posU Fr (nL j'') (segZ j'') l.val := by
    intro j'' l; unfold posU; rw [if_pos l.2]
  unfold mlPos
  simp only [SLe, SLt, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    refine ⟨rfl, ?_⟩
    rw [hllp] at h2
    by_contra hc
    have hc' : u ≤ l.val := by omega
    rcases lt_or_eq_of_le hc' with hc2 | hc2
    · have := main (segZ j') (nL j') (hnL j') u l.val hc2 (by omega)
      omega
    · rw [hc2] at h2; omega
  · rintro ⟨h1, h2⟩
    subst h1
    refine ⟨rfl, ?_⟩
    rw [hllp]
    exact main (segZ j') (nL j') (hnL j') l.val u h2 hu
