-- Prove2me | solution 1 for SensitivityRankedConstruction.gate_nested
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:01:33.526837+00:00
-- url     : https://prove2.me/submissions/ff0b1874-06e5-4931-aede-ae1a6d6edeeb

import Definitions.hex_08.hex_55.Def_Sensitivity214439_Phase0_Solutions_GateInvariants
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-!
# Nesting and strict identities of the actual gates

The finite recipe conditions below describe every possible pair of soft guard
counts at two grades. They include the extra zero-count information supplied
by a hard cutoff, so the warm rows can be checked without replacing their
semantics by a stronger condition.
-/
open SensitivityRankedConstruction
open scoped Classical


theorem passes_mono {I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    {a b : ℕ} (hab : a ≤ b) {x : I → Bool} (h : passes row b x) : passes row a x := by
  obtain ⟨j, hj, c, hc⟩ := h
  have ha : a < L := lt_of_le_of_lt hab (hj ▸ j.isLt)
  refine ⟨⟨a, ha⟩, rfl, c, hnested c ⟨a, ha⟩ j x (Fin.le_def.2 (by simp; omega)) hc⟩

theorem active_mono {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    {a b : ℕ} (hab : a ≤ b) {x : ((V × S) × I) → Bool} {chk : Finset (V × S)}
    (h : guardActive row b x chk) : guardActive row a x chk := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s, hs, passes_mono hnested hab hp⟩

theorem count_mono {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L} (hnested : Nested row)
    (guards : GuardFamily V S) (v : V) {a b : ℕ} (hab : a ≤ b) (x : ((V × S) × I) → Bool) :
    guardCount row guards v b x ≤ guardCount row guards v a x := by
  apply Finset.card_le_card
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, active_mono hnested hab hc.2⟩

theorem count_zero_of {V S I Color : Type} {L : ℕ} {row : RowFamily I Color L}
    (guards : GuardFamily V S) (v : V) (a : ℕ) (x : ((V × S) × I) → Bool)
    (h : ∀ c ∈ guards v, ¬ guardActive row a x c) : guardCount row guards v a x = 0 := by
  unfold guardCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

theorem _root_.solution {V S I Color : Type} {L : ℕ}
    {row : RowFamily I Color L} (hnested : Nested row)
    (guards : GuardFamily V S) {recipe : GateRecipe S L}
    (hrecipe : RecipeNesting recipe) : Nested (gateRow row guards recipe)  := by
  intro v i j x hij h
  obtain ⟨hs, hh, c, asg, hasg, hrows⟩ := h
  have hhard : recipe.hard j ≤ recipe.hard i := hrecipe.hard_antitone hij
  have hsoft : recipe.soft j ≤ recipe.soft i := hrecipe.soft_antitone hij
  have hcomp : GuardCompatible recipe.soft recipe.hard recipe.allowance i j
      (guardCount row guards v (recipe.soft i) x) (guardCount row guards v (recipe.soft j) x) := by
    refine ⟨count_mono hnested guards v hsoft x, hs, ?_, ?_, ?_⟩
    · intro e; rw [e]
    · intro e
      exact count_zero_of guards v _ x (fun c hc a => hh c hc (active_mono hnested e a))
    · intro e
      exact count_zero_of guards v _ x (fun c hc a => hh c hc (active_mono hnested e a))
  obtain ⟨hf, hass⟩ := hrecipe.assignments i j _ _ hij hcomp
  obtain ⟨weaker, hw, hle⟩ := hass asg hasg
  refine ⟨hf, fun c hc a => hh c hc (active_mono hnested hhard a), c, weaker, hw, fun s => ?_⟩
  exact hnested c (weaker s) (asg s) _ (hle s) (hrows s)


