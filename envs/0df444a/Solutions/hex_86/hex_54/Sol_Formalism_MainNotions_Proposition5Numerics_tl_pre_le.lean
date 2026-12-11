-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.tl_pre_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:36:40.771034+00:00
-- url     : https://prove2.me/submissions/4c097008-0960-4306-973a-2cd880086e14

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
    (hu : u < nL j + r) : tlPos Fr nL ⁻¹' SLe j (posU Fr (nL j) (segZ j) u) = NSet nL j (u + 1) := by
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
  have hfrp : ∀ j'' (m : Fin r), Fr.fr (segZ j'') (r - 1 - m.val) = posU Fr (nL j'') (segZ j'') (nL j'' + (r - 1 - m.val)) := by
    intro j'' m; unfold posU; rw [if_neg (by omega)]; congr 1; omega
  have iff_le : ∀ a b, a < nL j + r → b < nL j + r → (posU Fr (nL j) (segZ j) a < posU Fr (nL j) (segZ j) b ↔ a < b) := by
    intro a b ha hb
    constructor
    · intro h; by_contra hc
      rcases lt_or_eq_of_le (not_lt.mp hc) with h2 | h2
      · exact absurd h (not_lt.mpr (le_of_lt (main (segZ j) (nL j) (hnL j) b a h2 ha)))
      · rw [h2] at h; exact lt_irrefl _ h
    · exact fun h => main (segZ j) (nL j) (hnL j) a b h hb
  have iff_le2 : ∀ a b, a < nL j + r → b < nL j + r → (posU Fr (nL j) (segZ j) a ≤ posU Fr (nL j) (segZ j) b ↔ a ≤ b) := by
    intro a b ha hb
    rw [← not_lt, iff_le b a hb ha, not_lt]
  ext ⟨j', x⟩
  simp only [Set.mem_preimage, SLe, Set.mem_setOf_eq, NSet, Set.mem_union, tlPos]
  rcases x with l | m
  · simp only [posTL]
    constructor
    · rintro ⟨h1, h2⟩
      subst h1
      left
      refine ⟨l, rfl, ?_⟩
      rw [hllp] at h2
      have := (iff_le2 l.val u (by have := l.2; omega) hu).mp h2
      omega
    · rintro (⟨l', h, hl⟩ | ⟨m, h, _⟩)
      · cases h
        refine ⟨rfl, ?_⟩
        rw [hllp]
        exact (iff_le2 _ u (by have := l'.2; omega) hu).mpr (by omega)
      · cases h
  · simp only [posTL]
    constructor
    · rintro ⟨h1, h2⟩
      subst h1
      right
      refine ⟨m, rfl, ?_⟩
      rw [hfrp] at h2
      have := (iff_le2 _ u (by have := m.2; omega) hu).mp h2
      omega
    · rintro (⟨l', h, hl⟩ | ⟨m', h, hl⟩)
      · cases h
      · cases h
        refine ⟨rfl, ?_⟩
        rw [hfrp]
        exact (iff_le2 _ u (by have := m.2; omega) hu).mpr (by omega)
