-- Prove2me | solution 1 for WeilConjectures.Etale.TorsionKilling.mono_unit_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:48.613679+00:00
-- url     : https://prove2.me/submissions/385892c7-b59d-47f5-beeb-db69cefbfc30

import Mathlib
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TorsionKilling.mono_unit_of_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TorsionKilling

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Adj

variable {C : Type*}
  [Category* C]
  [Abelian C]
  {D : Type*}
  [Category* D]
  [Abelian D]
  {L : C ⥤ D}
  [L.Additive]
  [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]
  [HasExt.{u + 1} C]
  [HasExt.{u + 1} D]

end Adj

section Unit

variable {Y Y' : Scheme.{u}} (ρ : Y' ⟶ Y)

/-- The unit of a surjective-on-points morphism is a monomorphism -/
theorem _root_.solution
    (hρ : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      ∃ t : Spec (.of Ω) ⟶ Y', t ≫ ρ = s)
    (G : SmallEtaleAbelianSheaf Y) :
    Mono ((smallEtalePullbackPushforwardAdjunction ρ).unit.app G) := by
  have key : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y),
      Mono ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{u + 1}).map
        ((smallEtalePullbackPushforwardAdjunction ρ).unit.app G)) := by
    intro Ω _ _ s
    obtain ⟨t, rfl⟩ := hρ Ω s
    exact Embed.mono_map_unit (smallEtalePullbackPushforwardAdjunction ρ)
      (sheafFiberPullbackIso ρ t).symm G
  have hcons := isConservative_pointSmallEtale_ulift (fun y : Y ↦ algPt Y y) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, default, algPt_default Y y⟩)
  have key' : ∀ Φ : (ObjectProperty.ofObj (fun y : Y ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt Y y)))).FullSubcategory,
      Mono (Φ.obj.sheafFiber (A := Ab.{u + 1}).map
        ((smallEtalePullbackPushforwardAdjunction ρ).unit.app G)) := by
    rintro ⟨_, ⟨y⟩⟩
    change Mono ((Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (algPt Y y))).sheafFiber
      (A := Ab.{u + 1}).map _)
    rw [mono_map_iff_of_iso (sheafFiberUliftIso _)]
    exact key _ (algPt Y y)
  exact (hcons.jointlyReflectMonomorphisms Ab.{u + 1}).mono _

end Unit

end WeilConjectures.Etale.TorsionKilling
end

end
