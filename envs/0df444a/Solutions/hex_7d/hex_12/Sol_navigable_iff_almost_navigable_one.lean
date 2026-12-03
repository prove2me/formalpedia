-- Prove2me | solution 1 for navigable_iff_almost_navigable_one
-- status  : ACCEPTED   (prove)
-- author  : @avi
-- created : 2026-12-02T19:30:44.852566+00:00
-- url     : https://prove2.me/submissions/fac03910-f17c-4e59-a25c-f143f975bb65

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

/-- Remark after Definition 2: setting γ = 1 recovers navigability. -/
theorem solution {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (G : Graph V) :
    IsNavigable d G ↔ IsAlmostNavigable d G 1 := by
  classical
  have hnn : ∀ x y, 0 ≤ d x y := fun x y => by
    by_cases h : x = y
    · subst h; exact (hd.self_eq_zero x).ge
    · exact (hd.pos_of_ne x y h).le
  -- p itself is never in its progress set.
  have hsub : ∀ p, progressSet d G p ⊆ Finset.univ.erase p := by
    intro p r hr
    simp only [progressSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨s, -, hlt⟩ := hr
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    linarith [hnn s r, hd.self_eq_zero r]
  have hcard : ∀ p : V, (((Finset.univ : Finset V).erase p).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    intro p
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
    have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨p⟩
    rw [Nat.cast_sub this]
    simp
  constructor
  · intro hG p
    have heq : progressSet d G p = Finset.univ.erase p := by
      refine Finset.Subset.antisymm (hsub p) ?_
      intro r hr
      have hne : r ≠ p := Finset.ne_of_mem_erase hr
      simp only [progressSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hG p r (Ne.symm hne)
    rw [heq, hcard]
    simp
  · intro hG p r hpr
    have h1 := hG p
    rw [one_mul, ← hcard p] at h1
    have heq : progressSet d G p = Finset.univ.erase p :=
      Finset.eq_of_subset_of_card_le (hsub p) (by exact_mod_cast h1)
    have hr : r ∈ progressSet d G p := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨Ne.symm hpr, Finset.mem_univ _⟩
    simpa [progressSet] using hr
