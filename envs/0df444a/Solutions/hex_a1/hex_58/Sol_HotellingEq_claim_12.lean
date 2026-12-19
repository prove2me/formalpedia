-- Prove2me | solution 1 for HotellingEq.claim_12
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:39:40.122379+00:00
-- url     : https://prove2.me/submissions/9446396c-93ab-4b89-b064-4c32d1f71835

import Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight

open HotellingEq MeasureTheory

private lemma earlier (f : ℕ → Bool) (a m k : ℕ)
    (h : (List.range' a m).find? f = some k) : ∀ j, a ≤ j → j < k → f j = false := by
  induction m generalizing a with
  | zero => simp at h
  | succ m ih =>
    rw [List.range'_succ, List.find?_cons] at h
    split at h
    · simp at h; omega
    · rename_i hf
      intro j hj hjk
      by_cases e : j = a
      · simpa [e] using hf
      · exact ih _ h j (by omega) hjk

theorem solution (I : IntInstance) (m : ℕ) (s0 : ℕ → ℝ) (hs0 : IsSortedPNE I m s0) (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) (S : ℕ → ℝ) (hS : S = (a1After I.Pv I.R m s0 (t - 1)).s)
    (hnh : (a1After I.Pv I.R m s0 (t - 1)).halted = false)
    (k : ℕ) (hk : firstOutside I.R (t - 1) m S = some k) :
    (reflBot I.Pv (sBot S (k - 1)) ∪ refl2Bot I.Pv (sBot S (k - 1)) ∪ refl2Bot I.Pv (sBot S (k - 2)) ∪
        I.PvR) ∩ Set.Icc 0 (I.R : ℝ) ⊆ bit I.R (t - 1) := by
  classical
  let d := t - 1
  have prev : ∀ j, 1 ≤ j → j < k → S j ∈ bit I.R d := by
    intro j hj hjk
    simpa using earlier (fun u => decide (S u ∉ bit I.R d)) 1 m k hk j hj hjk
  let grid := fun y : ℝ => ∃ a : ℤ, y = (a : ℝ) / 2 ^ d
  have refl : ∀ y, grid y → ∀ p : ℕ, grid (fr y p) := by
    rintro _ ⟨a, rfl⟩ p
    refine ⟨2 * (p : ℤ) * 2 ^ d - a, ?_⟩
    unfold fr
    push_cast
    field_simp
  have two : ∀ j < k, ∀ y ∈ refl2Bot I.Pv (sBot S j), grid y := by
    intro j hj y hy
    unfold sBot at hy
    split at hy
    · rename_i h
      change y ∈ refl2Finset I.Pv (S j) at hy
      obtain ⟨⟨p, q⟩, _, rfl⟩ := Finset.mem_image.mp hy
      exact refl _ (refl _ (prev j h hj).2.2 p) q
    · exact False.elim (show y ∈ (∅ : Set ℝ) from hy)
  rintro y ⟨hy, hlo, hhi⟩
  refine ⟨hlo, hhi, ?_⟩
  rcases hy with ((hy | hy) | hy) | hy
  · unfold sBot at hy
    split at hy
    · rename_i h
      change y ∈ reflSet I.Pv (S (k - 1)) at hy
      obtain ⟨p, _, rfl⟩ := hy
      exact refl _ (prev _ h (by omega)).2.2 p
    · exact False.elim (show y ∈ (∅ : Set ℝ) from hy)
  · by_cases hk0 : k = 0
    · subst k; exact False.elim (show y ∈ (∅ : Set ℝ) from hy)
    exact two _ (by omega : k - 1 < k) _ hy
  · by_cases hk0 : k = 0
    · subst k; exact False.elim (show y ∈ (∅ : Set ℝ) from hy)
    exact two _ (by omega : k - 2 < k) _ hy
  · obtain ⟨p, _, rfl⟩ := hy
    refine ⟨(p : ℤ) * 2 ^ (t - 1), ?_⟩
    push_cast
    field_simp
