-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isAffine_QB
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:34:23.641609+00:00
-- url     : https://prove2.me/submissions/515ab314-9b8c-49a7-adc2-2af62cdcbddb

import Mathlib
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isAffine_QB`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Q

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B : Type) [CommRing B] [Algebra A B]

/-- The cover is affine over a principal chart -/
theorem _root_.solution [IsFinite p] (g : B[X])
    (hg : (cB i j hij B) ⁻¹' Set.range (jB i0 B) = {x | g ∉ x.asIdeal}) :
    IsAffine (QB i0 p i j hij B) := by
  have hr : (pullback.snd (jB i0 B) (cB i j hij B)).opensRange =
      (PrimeSpectrum.basicOpen g : (Spec (.of B[X])).Opens) := by
    ext x
    rw [SetLike.mem_coe, Scheme.Hom.mem_opensRange, ← Set.mem_range, Scheme.Pullback.range_snd, hg]
    rfl
  have hV : IsAffine (pullback (jB i0 B) (cB i j hij B)) := by
    have h1 : IsAffineOpen (pullback.snd (jB i0 B) (cB i j hij B)).opensRange :=
      hr ▸ IsAffineOpen.Spec_basicOpen (R := .of B[X]) g
    rw [← Scheme.Hom.image_top_eq_opensRange,
      Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion] at h1
    have : IsAffine (⊤ : (pullback (jB i0 B) (cB i j hij B)).Opens).toScheme := h1
    exact .of_isIso (Scheme.topIso _).inv
  have : IsAffineHom (pB i0 p B) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsAffineHom (pullback.snd (pB i0 p B) (pullback.fst (jB i0 B) (cB i j hij B))) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have := isAffine_of_isAffineHom
    (pullback.snd (pB i0 p B) (pullback.fst (jB i0 B) (cB i j hij B)))
  exact .of_isIso (pullbackRightPullbackFstIso (jB i0 B) (cB i j hij B) (pB i0 p B)).inv

end Q

section BC

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

variable (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']

end BC

section ChartXB

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B']

end ChartXB

section C0Facts

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p]
  (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

end C0Facts

end WeilConjectures.TraceFormula.Finiteness
end

end
