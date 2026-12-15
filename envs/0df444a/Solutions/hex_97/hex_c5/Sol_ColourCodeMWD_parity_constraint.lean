-- Prove2me | solution 1 for ColourCodeMWD.parity_constraint
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:02:19.363859+00:00
-- url     : https://prove2.me/submissions/2f50c991-d7af-4c57-8b4d-9b5c434721f5

import Mathlib
import Definitions.hex_8e.hex_f5.Def_ColourCodeMWD_Lattice

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

lemma three_aux (P Q R : Point) (x c : ZMod 3) (hP : nodeColour P = x)
    (hQ : nodeColour Q = x + 1) (hR : nodeColour R = x - 1) :
    (({P, Q, R} : Finset Point).filter (fun p => nodeColour p = c)).card = 1 := by
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton, hP, hQ, hR]
  have key : ∀ x c : ZMod 3, (x = c ∧ ¬ x + 1 = c ∧ ¬ x - 1 = c) ∨
      (¬ x = c ∧ x + 1 = c ∧ ¬ x - 1 = c) ∨ (¬ x = c ∧ ¬ x + 1 = c ∧ x - 1 = c) := by decide
  rcases key x c with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

lemma tri_colour_one (t : Triangle) (c : ZMod 3) :
    ((triangleVertices t).filter (fun p => nodeColour p = c)).card = 1 := by
  obtain ⟨b, u, v⟩ := t
  have h0 : nodeColour (u, v) = ((u - v : ℤ) : ZMod 3) := rfl
  have h1 : nodeColour (u + 1, v) = ((u - v : ℤ) : ZMod 3) + 1 := by
    unfold nodeColour; push_cast; ring
  have h2 : nodeColour (u, v + 1) = ((u - v : ℤ) : ZMod 3) - 1 := by
    unfold nodeColour; push_cast; ring
  have h3 : nodeColour (u + 1, v + 1) = ((u - v : ℤ) : ZMod 3) := by
    unfold nodeColour; push_cast; ring
  cases b
  · simp only [triangleVertices, Bool.false_eq_true, if_false]
    exact three_aux _ _ _ _ c h0 h1 h2
  · simp only [triangleVertices, if_true]
    have := three_aux (u + 1, v + 1) (u + 1, v) (u, v + 1) _ c h3 h1 h2
    convert this using 3
    ext p; simp; tauto

lemma parity_aux (E : Finset Triangle) (c : ZMod 3) :
    colourCount (syndromeOf E) c % 2 = E.card % 2 := by
  set V := (E.biUnion triangleVertices).filter (fun p => nodeColour p = c) with hV
  have hsum : ∑ p ∈ V, incidenceCount E p = E.card := by
    unfold incidenceCount
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← Finset.card_filter, ← tri_colour_one t c]
    congr 1
    ext p
    simp only [hV, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨⟨⟨t, ht, h'⟩, h⟩, h'⟩
  have hcnt : colourCount (syndromeOf E) c = (V.filter (fun p => Odd (incidenceCount E p))).card := by
    unfold colourCount syndromeOf
    rw [hV, Finset.filter_filter, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro p _
    tauto
  rw [hcnt, ← hsum, Finset.sum_nat_mod _ 2 (incidenceCount E), Finset.card_filter]
  have : ∀ p ∈ V, incidenceCount E p % 2 = if Odd (incidenceCount E p) then 1 else 0 := by
    intro p _
    by_cases h : Odd (incidenceCount E p)
    · simp [h, Nat.odd_iff.mp h]
    · simp [h, Nat.not_odd_iff_even.mp h |> Nat.even_iff.mp]
  rw [Finset.sum_congr rfl this]


open ColourCodeMWD QECDecodingHardness.AllThree

end ColourCodeMWD

open ColourCodeMWD QECDecodingHardness.AllThree

theorem solution :
    (∀ E : Finset Triangle,
      (∀ c c' : ZMod 3, colourCount (syndromeOf E) c % 2 = colourCount (syndromeOf E) c' % 2) ∧
      ∀ c : ZMod 3, colourCount (syndromeOf E) c % 2 = E.card % 2) ∧
    (∀ E C : Finset Triangle, IsErrorComponent E C →
      (∀ c c' : ZMod 3, colourCount (syndromeOf C) c % 2 = colourCount (syndromeOf C) c' % 2) ∧
      ∀ c : ZMod 3, colourCount (syndromeOf C) c % 2 = C.card % 2) := by
  have h : ∀ E : Finset Triangle,
      (∀ c c' : ZMod 3, colourCount (syndromeOf E) c % 2 = colourCount (syndromeOf E) c' % 2) ∧
      ∀ c : ZMod 3, colourCount (syndromeOf E) c % 2 = E.card % 2 :=
    fun E => ⟨fun c c' => (parity_aux E c).trans (parity_aux E c').symm, parity_aux E⟩
  exact ⟨h, fun E C _ => h C⟩
