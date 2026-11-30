-- Prove2me | solution 1 for N4Code.Y3_empty_iff_cond2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:17.386241+00:00
-- url     : https://prove2.me/submissions/2efb3576-a070-49d9-a5de-994553910f59

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4b.hex_16.Thm_N4Code_hammingDist_row0_row2_eq
import Theorems.hex_30.hex_a8.Thm_N4Code_hammingDist_row2_row3_eq
import Theorems.hex_c3.hex_56.Thm_N4Code_y3_nonempty_cases
import Theorems.hex_5e.hex_d0.Thm_N4Code_y3_nonempty_of_remaining_subcases
import Theorems.hex_9a.hex_38.Thm_N4Code_Y3_empty_of_cond2
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (hcol : C t = col1) (h07 : Columns07 C)
    (hEven13 : Even (hammingDist (row0 C) (row2 C)))
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    (∀ y : Word n, ¬ Y3 C t y) ↔
      (count C 1 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧ count C 5 = 0 ∧
        count C 7 = 0 ∧ Odd (count C 3) ∧ Odd (count C 6)) := by
  constructor
  · intro h
    have hEven13c : Even (count C 2 + count C 3 + count C 6 + count C 7) := by
      rw [hammingDist_row0_row2_eq C h07] at hEven13
      exact hEven13
    have c7_even_of : Even (count C 2 + count C 3 + count C 6) → Even (count C 7) := by
      intro h236
      rcases hEven13c with ⟨m, hm⟩
      rcases h236 with ⟨k, hk⟩
      exact ⟨m - k, by omega⟩
    have c7_odd_of : Odd (count C 2 + count C 3 + count C 6) → Odd (count C 7) := by
      intro h236
      rcases hEven13c with ⟨m, hm⟩
      rcases h236 with ⟨k, hk⟩
      refine ⟨m - k - 1, by omega⟩
    have hc1 : 1 ≤ count C 1 := count_pos_of_colVal C t (by rw [hcol]; decide)
    by_cases h2e : Even (count C 2)
    · by_cases h3e : Even (count C 3)
      · by_cases h6e : Even (count C 6)
        · -- case 1: all even
          have h7e : Even (count C 7) := by
            apply c7_even_of
            rcases h2e with ⟨a, ha⟩
            rcases h3e with ⟨b, hb⟩
            rcases h6e with ⟨c, hc⟩
            exact ⟨a + b + c, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven (Or.inl ⟨h2e, h3e, h6e, h7e⟩) with ⟨y, hy⟩
          exact (h y hy).elim
        · -- case 7: |6|,|7| odd; |2|,|3| even
          have h6o : Odd (count C 6) := Nat.not_even_iff_odd.mp h6e
          have h7o : Odd (count C 7) := by
            apply c7_odd_of
            rcases h2e with ⟨a, ha⟩
            rcases h3e with ⟨b, hb⟩
            rcases h6o with ⟨c, hc⟩
            exact ⟨a + b + c, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2e, h3e, h6o, h7o⟩)))))) with ⟨y, hy⟩
          exact (h y hy).elim
      · -- c3 odd
        have h3o : Odd (count C 3) := Nat.not_even_iff_odd.mp h3e
        by_cases h6e : Even (count C 6)
        · -- case 6: |3|,|7| odd; |2|,|6| even
          have h7o : Odd (count C 7) := by
            apply c7_odd_of
            rcases h2e with ⟨a, ha⟩
            rcases h3o with ⟨b, hb⟩
            rcases h6e with ⟨c, hc⟩
            exact ⟨a + b + c, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2e, h3o, h6e, h7o⟩)))))) with ⟨y, hy⟩
          exact (h y hy).elim
        · -- remaining: |3|,|6| odd; |2|,|7| even
          have h6o : Odd (count C 6) := Nat.not_even_iff_odd.mp h6e
          have h7e : Even (count C 7) := by
            apply c7_even_of
            rcases h2e with ⟨a, ha⟩
            rcases h3o with ⟨b, hb⟩
            rcases h6o with ⟨c, hc⟩
            exact ⟨a + b + c + 1, by omega⟩
          by_cases hsub : (0 < count C 2) ∨ (0 < count C 7) ∨
              (0 < count C 4 + count C 5) ∨ (3 ≤ count C 1)
          · rcases y3_nonempty_of_remaining_subcases C t hcol h07 h2e h3o h6o h7e hsub
              with ⟨y, hy⟩
            exact (h y hy).elim
          · have hnot2 : ¬ 0 < count C 2 := fun h => hsub (Or.inl h)
            have hnot7 : ¬ 0 < count C 7 := fun h => hsub (Or.inr (Or.inl h))
            have hnot45 : ¬ 0 < count C 4 + count C 5 :=
              fun h => hsub (Or.inr (Or.inr (Or.inl h)))
            have hnot1ge3 : ¬ 3 ≤ count C 1 :=
              fun h => hsub (Or.inr (Or.inr (Or.inr h)))
            have h2 : count C 2 = 0 := by omega
            have h7 : count C 7 = 0 := by omega
            have h45 : count C 4 + count C 5 = 0 := by omega
            have h4 : count C 4 = 0 := by omega
            have h5 : count C 5 = 0 := by omega
            have h1le2 : count C 1 ≤ 2 := by omega
            have h156 : Even (count C 1 + count C 2 + count C 5 + count C 6) := by
              rw [hammingDist_row2_row3_eq C h07] at heven
              exact heven
            have h1odd : Odd (count C 1) := by
              rcases h156 with ⟨m, hm⟩
              rcases h6o with ⟨k, hk⟩
              refine ⟨m - k - 1, by omega⟩
            have h1 : count C 1 = 1 := by
              rcases h1odd with ⟨a, ha⟩
              omega
            exact ⟨h1, h2, h4, h5, h7, h3o, h6o⟩
    · -- c2 odd
      have h2o : Odd (count C 2) := Nat.not_even_iff_odd.mp h2e
      by_cases h3e : Even (count C 3)
      · by_cases h6e : Even (count C 6)
        · -- case 5: |2|,|7| odd; |3|,|6| even
          have h7o : Odd (count C 7) := by
            apply c7_odd_of
            rcases h2o with ⟨a, ha⟩
            rcases h3e with ⟨b, hb⟩
            rcases h6e with ⟨c, hc⟩
            exact ⟨a + b + c, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2o, h3e, h6e, h7o⟩))))) with ⟨y, hy⟩
          exact (h y hy).elim
        · -- case 4: |2|,|6| odd; |3|,|7| even
          have h6o : Odd (count C 6) := Nat.not_even_iff_odd.mp h6e
          have h7e : Even (count C 7) := by
            apply c7_even_of
            rcases h2o with ⟨a, ha⟩
            rcases h3e with ⟨b, hb⟩
            rcases h6o with ⟨c, hc⟩
            exact ⟨a + b + c + 1, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2o, h3e, h6o, h7e⟩)))) with ⟨y, hy⟩
          exact (h y hy).elim
      · -- c3 odd
        have h3o : Odd (count C 3) := Nat.not_even_iff_odd.mp h3e
        by_cases h6e : Even (count C 6)
        · -- case 3: |2|,|3| odd; |6|,|7| even
          have h7e : Even (count C 7) := by
            apply c7_even_of
            rcases h2o with ⟨a, ha⟩
            rcases h3o with ⟨b, hb⟩
            rcases h6e with ⟨c, hc⟩
            exact ⟨a + b + c + 1, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven
            (Or.inr (Or.inr (Or.inl ⟨h2o, h3o, h6e, h7e⟩))) with ⟨y, hy⟩
          exact (h y hy).elim
        · -- case 2: all odd
          have h6o : Odd (count C 6) := Nat.not_even_iff_odd.mp h6e
          have h7o : Odd (count C 7) := by
            apply c7_odd_of
            rcases h2o with ⟨a, ha⟩
            rcases h3o with ⟨b, hb⟩
            rcases h6o with ⟨c, hc⟩
            exact ⟨a + b + c + 1, by omega⟩
          rcases y3_nonempty_cases C t hcol h07 heven
            (Or.inr (Or.inl ⟨h2o, h3o, h6o, h7o⟩)) with ⟨y, hy⟩
          exact (h y hy).elim
  · intro hii
    rcases hii with ⟨h1, h2, h4, h5, h7, h3o, h6o⟩
    exact Y3_empty_of_cond2 C t hcol h07 h1 h2 h4 h5 h7 h3o h6o
end N4Code
