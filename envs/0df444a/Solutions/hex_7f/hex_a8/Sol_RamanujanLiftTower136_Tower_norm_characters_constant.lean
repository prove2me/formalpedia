-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.norm_characters_constant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:00:14.759553+00:00
-- url     : https://prove2.me/submissions/d240f9b5-fa18-4e17-aabf-a2b6b18b9cba

import Mathlib.Algebra.Group.Subgroup.Map

namespace RamanujanLiftTower136.Tower.NCh136

theorem norm_char_invariant {G A B : Type} [Group G] [CommGroup A] [Group B]
    (N : G →* A) (χ : A →* B) (H K : Subgroup G) (hHK : K.map N ≤ H.map N)
    (hH : ∀ g : G, ∀ u ∈ H, χ (N (g * u)) = χ (N g)) :
    ∀ g : G, ∀ u ∈ K, χ (N (g * u)) = χ (N g) := by
  intro g u hu
  obtain ⟨w, hw, hwu⟩ := hHK ⟨u, hu, rfl⟩
  have h1 : N (g * u) = N (g * w) := by rw [map_mul, map_mul, hwu]
  rw [h1, hH g w hw]

theorem constant_of_single_double_coset {G X : Type} [Group G] (Γ K : Subgroup G) (h : G → X)
    (hΓ : ∀ γ ∈ Γ, ∀ g, h (γ * g) = h g) (hK : ∀ k ∈ K, ∀ g, h (g * k) = h g)
    (hone : ∀ g g' : G, ∃ γ ∈ Γ, ∃ k ∈ K, g' = γ * g * k) :
    ∀ g g' : G, h g = h g' := by
  intro g g'
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hone g g'
  rw [hK k hk, hΓ γ hγ]

end RamanujanLiftTower136.Tower.NCh136

theorem solution :
    (∀ {G A B : Type} [Group G] [CommGroup A] [Group B] (N : G →* A) (χ : A →* B)
      (H K : Subgroup G), K.map N ≤ H.map N →
      (∀ g : G, ∀ u ∈ H, χ (N (g * u)) = χ (N g)) →
      ∀ g : G, ∀ u ∈ K, χ (N (g * u)) = χ (N g)) ∧
    (∀ {G X : Type} [Group G] (Γ K : Subgroup G) (h : G → X),
      (∀ γ ∈ Γ, ∀ g, h (γ * g) = h g) → (∀ k ∈ K, ∀ g, h (g * k) = h g) →
      (∀ g g' : G, ∃ γ ∈ Γ, ∃ k ∈ K, g' = γ * g * k) →
      ∀ g g' : G, h g = h g') :=
  ⟨fun N χ H K h1 h2 => RamanujanLiftTower136.Tower.NCh136.norm_char_invariant N χ H K h1 h2,
    fun Γ K h h1 h2 h3 => RamanujanLiftTower136.Tower.NCh136.constant_of_single_double_coset Γ K h h1 h2 h3⟩
