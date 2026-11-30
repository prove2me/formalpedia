-- Prove2me | solution 1 for SensitivityUnaryGainNumeric.mem_warmStates
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:57:40.646862+00:00
-- url     : https://prove2.me/submissions/88b99758-954c-47ca-9804-340c2cdd3dd4

import Definitions.hex_e0.hex_53.Def_Sensitivity214439_Phase0_Solutions_UnaryGainNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace SensitivityUnaryGainNumeric
end SensitivityUnaryGainNumeric


/-!
Finite prescribed-gain checks for the literal unary recipe.  The weak source
may be ordinary, so soft and hard counts are kept separately.  At a warm
destination only zero, one, or two originally positive soft guards can occur.
All own heights, including the completely false height zero, are covered.
-/
open SensitivityUnaryGainNumeric


theorem _root_.solution (r : Recipe) (j : Fin 12) (s : State) :
    s ∈ warmStates r j ↔ s.height ≤ 12 ∧ s.guards.length ≤ 2 ∧
      ∀ old ∈ s.guards, r.soft j < old ∧ old ≤ 12  := by
  have hg : ∀ (L : List ℕ) (g : List ℕ), g ∈ SensitivityLocalNumeric.guardLists L ↔ g.length ≤ 2 ∧ ∀ h ∈ g, h ∈ L := by
    intro L g
    unfold SensitivityLocalNumeric.guardLists
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap]
    constructor
    · rintro ((rfl | ⟨a, ha, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) <;> simp_all
    · rintro ⟨hl, hm⟩
      match g, hl, hm with
      | [], _, _ => simp
      | [a], _, hm => exact Or.inl (Or.inr ⟨a, hm a (by simp), rfl⟩)
      | [a,b], _, hm => exact Or.inr ⟨a, hm a (by simp), b, hm b (by simp), rfl⟩
      | _ :: _ :: _ :: _, hl, _ => simp at hl
  have hgh : ∀ h, h ∈ guardHeights r j ↔ r.soft j < h ∧ h ≤ 12 := by
    intro h
    unfold guardHeights
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    omega
  obtain ⟨a, g⟩ := s
  unfold warmStates
  simp only [List.mem_flatMap, List.mem_map, State.mk.injEq, List.mem_range]
  constructor
  · rintro ⟨a', ha', g', hg', rfl, rfl⟩
    rw [hg] at hg'
    exact ⟨by omega, hg'.1, fun h hh => (hgh h).1 (hg'.2 h hh)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, by omega, g, (hg _ _).2 ⟨h2, fun h hh => (hgh h).2 (h3 h hh)⟩, rfl, rfl⟩


