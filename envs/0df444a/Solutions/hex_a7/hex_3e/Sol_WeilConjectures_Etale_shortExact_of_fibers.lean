-- Prove2me | solution 1 for WeilConjectures.Etale.shortExact_of_fibers
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:08.800217+00:00
-- url     : https://prove2.me/submissions/0258b286-c8df-4b81-84d5-db3897d39b48

import Mathlib
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shortExact_of_fibers`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

open ZeroObject in

/-- Short exactness of étale sheaves can be tested on a conservative family of points -/
theorem _root_.solution {T : Scheme.{u}}
    {P : ObjectProperty (smallEtaleSiteTopology T).Point.{u + 1}}
    (hP : P.IsConservativeFamilyOfPoints) (S : ShortComplex (SmallEtaleAbelianSheaf T))
    (h : ∀ Φ : P.FullSubcategory, (S.map (Φ.obj.sheafFiber (A := Ab.{u + 1}))).ShortExact) :
    S.ShortExact := by
  have hm : Mono S.f := by
    have : ∀ Φ : P.FullSubcategory, Mono (Φ.obj.sheafFiber (A := Ab.{u + 1}).map S.f) :=
      fun Φ ↦ (h Φ).mono_f
    exact (hP.jointlyReflectMonomorphisms Ab.{u + 1}).mono _
  have he : Epi S.g := by
    have : ∀ Φ : P.FullSubcategory, Epi (Φ.obj.sheafFiber (A := Ab.{u + 1}).map S.g) :=
      fun Φ ↦ (h Φ).epi_g
    exact (hP.jointlyReflectEpimorphisms Ab.{u + 1}).epi _
  refine ⟨?_⟩
  rw [ShortComplex.exact_iff_isZero_homology]
  let f : S.homology ⟶ 0 := 0
  have : ∀ Φ : P.FullSubcategory, IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map f) := by
    intro Φ
    have hz : IsZero (S.map (Φ.obj.sheafFiber (A := Ab.{u + 1}))).homology :=
      (ShortComplex.exact_iff_isZero_homology _).1 (h Φ).exact
    exact isIso_of_source_target_iso_zero _
      ((S.mapHomologyIso _).symm ≪≫ hz.isoZero)
      ((Φ.obj.sheafFiber (A := Ab.{u + 1})).map_isZero (isZero_zero _)).isoZero
  have := (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso f
  exact IsZero.of_iso (isZero_zero _) (asIso f)

end WeilConjectures.Etale
end

end
