-- Prove2me | solution 1 for WeilConjectures.ProjLine.chartiota_bcMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:39.203424+00:00
-- url     : https://prove2.me/submissions/742f012f-7d17-4e62-9d80-b7bc6d56ed86

import Mathlib
import Definitions.hex_7f.hex_82.Def_WeilConjectures_ProjectiveLine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ProjLine.chartiota_bcMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace WeilConjectures.ProjLine

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

open CommRingCat (ofHom)

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

open P1Over

section baseChange

variable (A' : Type u) [CommRing A'] [Algebra R A'] [Algebra A A'] [IsScalarTower R A A']

/-- The chart inclusions of $\mathbb P^1$ commute with base change -/
@[reassoc]
theorem _root_.solution (i j : Fin 2) (hij : i ≠ j) :
    chartι R A' i j hij ≫ bcMap R A A' =
      Spec.map (ofHom (Polynomial.mapRingHom (algebraMap A A'))) ≫ chartι R A i j hij := by
  apply pullback.hom_ext
  · change _ ≫ _ ≫ toBase R A = _ ≫ _ ≫ toBase R A
    rw [bcMap_toBase, chartι_toBase, chartι_toBase, ← Category.assoc, SpecMap_comp]
    congr 3
    ext z
    simp [chartHom, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · change _ ≫ _ ≫ π R A = _ ≫ _ ≫ π R A
    rw [bcMap_π, chartι_π_assoc, chartι_π, SpecMap_comp, SpecMap_comp]
    congr 2
    ext a
    simp

end baseChange

end WeilConjectures.ProjLine
end

end
