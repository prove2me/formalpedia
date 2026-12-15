-- Prove2me | solution 1 for BrownOzawa.IsNuclearMap.of_approx
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T08:01:02.363802+00:00
-- url     : https://prove2.me/submissions/a0bb6982-9ba7-4a28-9f58-3d5e9bf6cf7c

import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

end
end BrownOzawa
end

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
theorem solution {θ : A → B}
    (h : ∀ (F : Finset A) (ε : ℝ), 0 < ε →
      ∃ θ' : A → B, IsNuclearMap θ' ∧ ∀ a ∈ F, ‖θ' a - θ a‖ < ε) :
    IsNuclearMap θ := by
  intro F ε hε
  obtain ⟨θ', hθ', hclose⟩ := h F (ε / 2) (half_pos hε)
  obtain ⟨k, φ, ψ, hφ, hψ, happ⟩ := hθ' F (ε / 2) (half_pos hε)
  refine ⟨k, φ, ψ, hφ, hψ, fun a ha => ?_⟩
  calc ‖ψ (φ a) - θ a‖ = ‖(ψ (φ a) - θ' a) + (θ' a - θ a)‖ := by abel_nf
    _ ≤ ‖ψ (φ a) - θ' a‖ + ‖θ' a - θ a‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (happ a ha) (hclose a ha)
    _ = ε := add_halves ε
