-- Prove2me | solution 1 for TreeCoverHarmonicSharp.pairedStar_covers_all
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:04:15.372654+00:00
-- url     : https://prove2.me/submissions/6f984c83-245a-423e-b324-06ce01256365

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (m u v : Nat) (hu : u < 2 * m) (hv : v < 2 * m) :
    ∃ t : Nat, t < m + 1 ∧ homeCovers (pairedStarLabel m t) u v := by
  by_cases huv : u = v
  · subst huv
    refine ⟨u / 2, by omega, ?_⟩
    unfold homeCovers pairedStarLabel
    have ht_lt : u / 2 < m := by omega
    simp only [ht_lt, ↓reduceIte]
    exact ⟨trivial, Or.inl trivial⟩
  · by_cases hdiv : u / 2 = v / 2
    · refine ⟨m, Nat.lt_succ_self m, ?_⟩
      have hm_not_lt : ¬ (m < m) := Nat.lt_irrefl m
      unfold homeCovers pairedStarLabel
      simp only [hm_not_lt, ↓reduceIte, hdiv]
      constructor
      · trivial
      · have hu_mod : u % 2 = 0 ∨ u % 2 = 1 := by omega
        have hv_mod : v % 2 = 0 ∨ v % 2 = 1 := by omega
        rcases hu_mod with h0 | h1
        · left; omega
        · rcases hv_mod with h0' | h1'
          · right; omega
          · omega
    · by_cases hlt : u / 2 < v / 2
      · by_cases hpar : u % 2 = v % 2
        · refine ⟨u / 2, by omega, ?_⟩
          unfold homeCovers pairedStarLabel
          have ht_lt : u / 2 < m := by omega
          have hv_ne : v / 2 ≠ u / 2 := by omega
          simp only [ht_lt, ↓reduceIte, hv_ne, hlt]
          exact ⟨by omega, Or.inl trivial⟩
        · refine ⟨v / 2, by omega, ?_⟩
          unfold homeCovers pairedStarLabel
          have ht_lt : v / 2 < m := by omega
          have hu_ne : u / 2 ≠ v / 2 := by omega
          have hnot : ¬ (v / 2 < u / 2) := by omega
          simp only [ht_lt, ↓reduceIte, hu_ne, hnot]
          exact ⟨by omega, Or.inr (by omega)⟩
      · have hgt : v / 2 < u / 2 := by omega
        by_cases hpar : u % 2 = v % 2
        · refine ⟨v / 2, by omega, ?_⟩
          unfold homeCovers pairedStarLabel
          have ht_lt : v / 2 < m := by omega
          have hu_ne : u / 2 ≠ v / 2 := by omega
          simp only [ht_lt, ↓reduceIte, hu_ne, hgt]
          exact ⟨by omega, Or.inr (by omega)⟩
        · refine ⟨u / 2, by omega, ?_⟩
          unfold homeCovers pairedStarLabel
          have ht_lt : u / 2 < m := by omega
          have hv_ne : v / 2 ≠ u / 2 := by omega
          have hnot : ¬ (u / 2 < v / 2) := by omega
          simp only [ht_lt, ↓reduceIte, hv_ne, hnot]
          exact ⟨by omega, Or.inl trivial⟩
