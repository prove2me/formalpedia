-- Prove2me | solution 1 for WeilConjectures.Etale.B7.mono_of_fibers
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:23:13.649147+00:00
-- url     : https://prove2.me/submissions/8b324c22-a131-44d2-9cc9-abffb67eac0c

import Mathlib
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.mono_of_fibers`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Etale.B7.hasFiniteBiproducts_smallEtaleAbelianSheaf

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {A : Type u}
  [CommRing A]

section Fibers

variable {Y : Scheme.{u}}

/-- Monomorphisms of étale sheaves are detected on geometric stalks -/
theorem _root_.solution {G H : SmallEtaleAbelianSheaf Y} (f : G ⟶ H)
    (key : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      Mono ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u + 1}).map f)) : Mono f := by
  have hcons := isConservative_pointSmallEtale_ulift (fun y : Y ↦ algPt Y y) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, default, algPt_default Y y⟩)
  have key' : ∀ Φ : (ObjectProperty.ofObj (fun y : Y ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt Y y)))).FullSubcategory,
      Mono (Φ.obj.sheafFiber (A := Ab.{u + 1}).map f) := by
    rintro ⟨_, ⟨y⟩⟩
    change Mono ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt Y y))).sheafFiber
      (A := Ab.{u + 1}).map _)
    rw [mono_map_iff_of_iso (sheafFiberUliftIso _)]
    exact key _ (algPt Y y)
  exact (hcons.jointlyReflectMonomorphisms Ab.{u + 1}).mono _

end Fibers

end WeilConjectures.Etale.B7
end

end
