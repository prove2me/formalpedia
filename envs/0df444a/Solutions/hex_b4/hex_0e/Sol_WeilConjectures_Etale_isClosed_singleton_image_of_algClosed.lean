-- Prove2me | solution 1 for WeilConjectures.Etale.isClosed_singleton_image_of_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:41.838932+00:00
-- url     : https://prove2.me/submissions/cf30e9e8-5232-4f96-a646-2f425e1d62f7

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isClosed_singleton_image_of_algClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Morphisms of schemes locally of finite type over a field map closed points to closed points -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) [LocallyOfFiniteType fX] (fY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType fY]
    (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : X) (hx : IsClosed ({x} : Set X)) :
    IsClosed ({g x} : Set Y) := by
  have hq : (pointOfClosedPoint fX x hx ≫ g) ≫ fY = 𝟙 _ := by
    rw [Category.assoc, hg, pointOfClosedPoint_comp]
  have h := ((pointEquivClosedPoint fY) ⟨_, hq⟩).2
  simp only [pointEquivClosedPoint_apply_coe] at h
  have e : (pointOfClosedPoint fX x hx ≫ g) (IsLocalRing.closedPoint K) = g x := by
    simp only [Function.comp_apply, Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp]
    exact congrArg g (pointOfClosedPoint_apply fX x hx _)
  rw [e] at h
  exact h

end WeilConjectures.Etale
end

end
