-- Prove2me | solution 1 for AlgebraicGeometry.Smooth.exists_etale_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:26.61283+00:00
-- url     : https://prove2.me/submissions/b4f3a826-e6ca-4827-bb8b-4240662d97fd

import Mathlib
import Theorems.hex_65.hex_b9.Thm_Algebra_IsStandardSmoothOfRelativeDimension_exists_etale_aeval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Smooth.exists_etale_coordinates`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

/-- Étale coordinates for a smooth morphism -/
theorem _root_.solution {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (x : X) :
    ∃ (S₀ : S.Opens) (_ : IsAffineOpen S₀) (W : X.Opens) (_ : IsAffineOpen W) (_ : x ∈ W)
      (e : W ≤ f ⁻¹ᵁ S₀) (d : ℕ) (t : Fin d → Γ(X, W)),
      (MvPolynomial.eval₂Hom (f.appLE S₀ W e).hom t).Etale := by
  obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ := Smooth.exists_isStandardSmooth f x
  let _ := (f.appLE U V e).hom.toAlgebra
  have hS : Algebra.IsStandardSmooth Γ(S, U) Γ(X, V) := hstd
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hS.out
  have : Algebra.IsStandardSmoothOfRelativeDimension P.dimension Γ(S, U) Γ(X, V) :=
    P.isStandardSmoothOfRelativeDimension rfl
  obtain ⟨t, ht⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_aeval
    (R := Γ(S, U)) (S := Γ(X, V)) P.dimension
  exact ⟨U, hU, V, hV, hxV, e, P.dimension, t, ht⟩

end
