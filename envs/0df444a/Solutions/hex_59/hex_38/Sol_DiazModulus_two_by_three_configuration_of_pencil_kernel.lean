-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_pencil_kernel
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:33:57.251507+00:00
-- url     : https://prove2.me/submissions/b13090d2-5b50-442a-8ee2-86a560e0bc11

import Mathlib

open Polynomial

namespace DiazModulus

/-- A pencil `(a, b)` of linearly independent polynomials and a space `Z` of dimension `≥ 3` with
`aZ, bZ ⊆ F` give a configuration in `F`. -/
theorem two_by_three_configuration_of_pencil_kernel {k : Type*} [Field k] (F : Submodule k k[X]) (a b : k[X])
    (hab : LinearIndependent k ![a, b]) (Z : Submodule k k[X]) (hZ : 3 ≤ Module.finrank k Z)
    (hZF : ∀ z ∈ Z, a * z ∈ F ∧ b * z ∈ F) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  have : Module.Finite k Z := Module.finite_of_finrank_pos (by omega)
  let B := Module.finBasis k Z
  refine ⟨![a, b], fun j => ((B (Fin.castLE hZ j) : Z) : k[X]), hab, ?_, ?_⟩
  · have h1 : LinearIndependent k (fun j : Fin 3 => B (Fin.castLE hZ j)) :=
      B.linearIndependent.comp _ (Fin.castLE_injective hZ)
    exact h1.map' Z.subtype (Submodule.ker_subtype Z)
  · intro i j
    have hz := hZF _ (B (Fin.castLE hZ j)).2
    fin_cases i
    · simpa using hz.1
    · simpa using hz.2

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (F : Submodule k k[X]) (a b : k[X])
    (hab : LinearIndependent k ![a, b]) (Z : Submodule k k[X]) (hZ : 3 ≤ Module.finrank k Z)
    (hZF : ∀ z ∈ Z, a * z ∈ F ∧ b * z ∈ F) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_pencil_kernel F a b hab Z hZ hZF
