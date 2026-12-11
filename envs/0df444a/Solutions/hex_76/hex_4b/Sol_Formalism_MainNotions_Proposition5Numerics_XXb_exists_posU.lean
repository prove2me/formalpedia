-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.XXb.exists_posU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:26:31.802875+00:00
-- url     : https://prove2.me/submissions/145c4a6d-9572-41d0-aad2-52672d1b08cf

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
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
open Formalism.MainNotions.Proposition5Numerics.XXb
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
theorem solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (N : ℕ) (hN : N = (Fr.LLset j).card) (x : ℤ)
    (hx : x ∈ Fr.letters j) (hW : ¬ Fr.IsW j x) : ∃ u, u < N + r ∧ posU Fr N j u = x := by
  obtain ⟨h1, hper, hmono, hgap, hfr, hbet, hLL, hcard, hold⟩ := hV
  have hx' := hx
  unfold Frames.letters at hx'
  rw [Finset.mem_filter, Finset.mem_Icc] at hx'
  have hnW : Fr.fr (j-1) (r-1) < x := by
    unfold Frames.IsW at hW; omega
  by_cases hlt : x < Fr.fr j 0
  · have hmem : x ∈ Fr.LLset j := by
      unfold Frames.LLset; rw [Finset.mem_filter, Finset.mem_Ioo]; exact ⟨⟨hnW, hlt⟩, hx'.2⟩
    have hmem' : x ∈ (Fr.LLset j).sort (· ≤ ·) := by rw [Finset.mem_sort]; exact hmem
    obtain ⟨l, hl, hxl⟩ := List.getElem_of_mem hmem'
    have hlen : ((Fr.LLset j).sort (· ≤ ·)).length = N := by rw [Finset.length_sort, hN]
    refine ⟨l, by omega, ?_⟩
    unfold posU llPos
    rw [if_pos (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, hxl]
  · push_neg at hlt
    have hr : 0 < r := by omega
    have hxle := hx'.1.2
    -- find i with fr j i = x
    have key : ∀ i, i < r → Fr.fr j i ≤ x → ∃ k, k < r ∧ Fr.fr j k = x := by
      intro i
      induction' h : r - 1 - i with m ih generalizing i
      · intro hi hle
        have : i = r - 1 := by omega
        subst this
        exact ⟨r-1, by omega, le_antisymm hle hxle⟩
      · intro hi hle
        rcases lt_or_eq_of_le hle with hlt2 | heq
        · have hi1 : i + 1 < r := by omega
          by_cases h3 : Fr.fr j (i+1) ≤ x
          · exact ih (i+1) (by omega) hi1 h3
          · push_neg at h3
            exact absurd hx'.2 (hbet j i x hi1 hlt2 h3)
        · exact ⟨i, hi, heq⟩
    obtain ⟨k, hk, hkx⟩ := key 0 hr hlt
    refine ⟨N + k, by omega, ?_⟩
    unfold posU
    rw [if_neg (by omega)]
    simpa using hkx
