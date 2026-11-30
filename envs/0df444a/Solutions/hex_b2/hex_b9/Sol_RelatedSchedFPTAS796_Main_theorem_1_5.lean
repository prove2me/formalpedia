-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.theorem_1_5
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:43:04.785999+00:00
-- url     : https://prove2.me/submissions/a7e6de1e-264b-4f77-bb8d-c05e2e2e48f7

import Definitions.hex_11.hex_28.Def_RelatedSchedFPTAS796_Main_Lattice
import Theorems.hex_ff.hex_a0.Thm_Finset_mul_kneser

set_option autoImplicit false

open RelatedSchedFPTAS796.Main
open scoped Pointwise

theorem solution {G : Type*} [AddCommGroup G] [Finite G] (X Y : Set G)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (Nat.card ↥(X + (symG (X + Y) : Set G)) : ℤ) + Nat.card ↥(Y + (symG (X + Y) : Set G))
        - Nat.card (symG (X + Y)) ≤ Nat.card ↥(X + Y) ∧
      (Nat.card X : ℤ) + Nat.card Y - Nat.card (symG (X + Y)) ≤
        (Nat.card ↥(X + (symG (X + Y) : Set G)) : ℤ) + Nat.card ↥(Y + (symG (X + Y) : Set G))
          - Nat.card (symG (X + Y)) := by
  classical
  let X' : Set (Multiplicative G) := X
  let Y' : Set (Multiplicative G) := Y
  let A := X'.toFinite.toFinset
  let B := Y'.toFinite.toFinset
  let view (s : Finset (Multiplicative G)) : Set G := {x | Multiplicative.ofAdd x ∈ s}
  have hA : (A : Set (Multiplicative G)) = X' := Set.Finite.coe_toFinset _
  have hB : (B : Set (Multiplicative G)) = Y' := Set.Finite.coe_toFinset _
  have hAB : view (A * B) = X + Y := by
    change ((A * B : Finset (Multiplicative G)) : Set (Multiplicative G)) = X' * Y'
    rw [Finset.coe_mul, hA, hB]
  have hne : (A * B).Nonempty := by
    obtain ⟨x, hx⟩ := hX.add hY
    have hx' : x ∈ view (A * B) := hAB ▸ hx
    exact ⟨Multiplicative.ofAdd x, hx'⟩
  let H := (A * B).mulStab
  have hH : view H = (symG (X + Y) : Set G) := by
    ext g
    change Multiplicative.ofAdd g ∈ (A * B).mulStab ↔ g ∈ symG (X + Y)
    rw [Finset.mem_mulStab' hne]
    change (∀ ⦃x : G⦄, x ∈ view (A * B) → g + x ∈ view (A * B)) ↔
      g ∈ AddAction.stabilizer G (X + Y)
    rw [hAB]
    exact (AddAction.mem_stabilizer_set' (G := G) (a := g) (X + Y).toFinite).symm
  have hAH : view (A * H) =
      X + (symG (X + Y) : Set G) := by
    have hA' : view A = X := hA
    exact (Finset.coe_mul A H).trans (congrArg₂ (· + ·) hA' hH)
  have hBH : view (B * H) =
      Y + (symG (X + Y) : Set G) := by
    have hB' : view B = Y := hB
    exact (Finset.coe_mul B H).trans (congrArg₂ (· + ·) hB' hH)
  have of_finset (s : Finset (Multiplicative G)) : Nat.card ↥(view s) = s.card := by
    change Nat.card ↥s = s.card
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  constructor
  · change (Nat.card ↥(X + (symG (X + Y) : Set G)) : ℤ) + Nat.card ↥(Y + (symG (X + Y) : Set G))
        - Nat.card ↥(symG (X + Y) : Set G) ≤ Nat.card ↥(X + Y)
    rw [← hAH, ← hBH, ← hH, ← hAB, of_finset, of_finset, of_finset, of_finset]
    have h : ((A * H).card : ℤ) + (B * H).card ≤ (A * B : Finset _).card + H.card := by
      exact_mod_cast Finset.mul_kneser A B
    omega
  · have hx : X ⊆ X + (symG (X + Y) : Set G) := fun x hx =>
      Set.mem_add.mpr ⟨x, hx, 0, (symG (X + Y)).zero_mem, add_zero x⟩
    have hy : Y ⊆ Y + (symG (X + Y) : Set G) := fun y hy =>
      Set.mem_add.mpr ⟨y, hy, 0, (symG (X + Y)).zero_mem, add_zero y⟩
    exact sub_le_sub_right (add_le_add
      (Int.ofNat_le.mpr (Nat.card_le_card_of_injective (Set.inclusion hx) (Set.inclusion_injective hx)))
      (Int.ofNat_le.mpr (Nat.card_le_card_of_injective (Set.inclusion hy) (Set.inclusion_injective hy)))) _


