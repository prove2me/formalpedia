-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_mul_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:38.124465+00:00
-- url     : https://prove2.me/submissions/cbb40679-83c6-4a13-908e-b70a29705f5c

import Mathlib

open Polynomial

namespace DiazModulus

/-- A configuration in `F'` gives one in `g · F'` (`g ≠ 0`). -/
theorem two_by_three_configuration_of_mul_common_factor {k : Type*} [Field k] (g : k[X]) (hg : g ≠ 0) (F F' : Submodule k k[X])
    (hF : ∀ f : k[X], f ∈ F ↔ ∃ f' ∈ F', f = g * f')
    (hF' : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hF'
  have hinj : Function.Injective (LinearMap.mulLeft k g) := fun p q h => by
    simpa [LinearMap.mulLeft_apply, hg] using h
  refine ⟨fun i => g * x i, y, ?_, hy, ?_⟩
  · exact hx.map' (LinearMap.mulLeft k g) (LinearMap.ker_eq_bot.mpr hinj)
  · intro i j
    rw [hF]
    exact ⟨x i * y j, hxy i j, by ring⟩

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (g : k[X]) (hg : g ≠ 0) (F F' : Submodule k k[X])
    (hF : ∀ f : k[X], f ∈ F ↔ ∃ f' ∈ F', f = g * f')
    (hF' : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_mul_common_factor g hg F F' hF hF'
