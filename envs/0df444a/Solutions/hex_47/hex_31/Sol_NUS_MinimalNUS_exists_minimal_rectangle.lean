-- Prove2me | solution 1 for NUS.MinimalNUS.exists_minimal_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:16:47.813085+00:00
-- url     : https://prove2.me/submissions/e51b44d7-3bf1-46a8-acea-63dae18c11b2

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing)
    {X Y : Finset (Fin n)} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y) :
    ∃ X' Y', X' ⊆ X ∧ Y' ⊆ Y ∧ X'.Nonempty ∧ Y'.Nonempty ∧
      (∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y') ∧
      ∀ X'' Y'', X'' ⊆ X' → Y'' ⊆ Y' → X''.Nonempty → Y''.Nonempty →
        (∀ t ∈ rectangle X'' Y'', P.μ t ∈ rectangle X'' Y'') →
        X'' = X' ∧ Y'' = Y' := by
  classical
  let Good : ℕ → Prop := fun k => ∃ X' Y', X' ⊆ X ∧ Y' ⊆ Y ∧
    X'.Nonempty ∧ Y'.Nonempty ∧
    (∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y') ∧
    X'.card + Y'.card = k
  have hex : ∃ k, Good k := ⟨X.card + Y.card, X, Y, Subset.rfl, Subset.rfl,
    hX, hY, hinv, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨X', Y', hXsub, hYsub, hXne, hYne, hinv', hcard⟩ := Nat.find_spec hex
  refine ⟨X', Y', hXsub, hYsub, hXne, hYne, hinv', ?_⟩
  intro X'' Y'' hXX hYY hX'' hY'' hinv''
  have hgood : Good (X''.card + Y''.card) :=
    ⟨X'', Y'', hXX.trans hXsub, hYY.trans hYsub, hX'', hY'', hinv'', rfl⟩
  have hmincard : k₀ ≤ X''.card + Y''.card := Nat.find_min' hex hgood
  have hleX := Finset.card_le_card hXX
  have hleY := Finset.card_le_card hYY
  dsimp only [k₀] at hmincard
  have hsum : X''.card + Y''.card = X'.card + Y'.card := by
    omega
  have heqX : X''.card = X'.card := by omega
  have heqY : Y''.card = Y'.card := by omega
  exact ⟨Finset.eq_of_subset_of_card_le hXX heqX.ge,
    Finset.eq_of_subset_of_card_le hYY heqY.ge⟩
end NUS.MinimalNUS
