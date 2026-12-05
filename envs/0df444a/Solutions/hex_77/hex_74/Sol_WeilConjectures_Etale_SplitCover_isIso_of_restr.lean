-- Prove2me | solution 1 for WeilConjectures.Etale.SplitCover.isIso_of_restr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:24:52.387618+00:00
-- url     : https://prove2.me/submissions/2db74093-d06f-49d4-9250-d2ce8bf1f651

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.SplitCover.isIso_of_restr`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open scoped ZeroObject

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Biproduct

variable {C D : Type*}
  [Category* C]
  [Category* D]
  [Preadditive C]
  [Preadditive D]
  [HasFiniteBiproducts C]
  (G : C ⥤ D)
  [G.Additive]

end Biproduct

namespace SplitCover

variable {X Y : Scheme.{u}} {π : Y ⟶ X} (S : SplitCover π)

set_option backward.isDefEq.respectTransparency false in

/-- Isomorphisms of sheaves are detected on the pieces of a split cover -/
theorem _root_.solution {H₁ H₂ : SmallEtaleAbelianSheaf Y} (φ : H₁ ⟶ H₂)
    (h : ∀ k, IsIso ((restr (S.σ k)).map φ)) : IsIso φ := by
  let s := fun i : Fin S.n × X ↦ geomPt X i.2 ≫ S.σ i.1
  have hs : ⋃ i, Set.range (s i) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨k, x, rfl⟩ := S.cover y
    exact ⟨(k, x), default, by
      change S.σ k (geomPt X x default) = S.σ k x
      rw [geomPt_default]⟩
  have hP := isConservative_pointSmallEtale_ulift s hs
  have key : ∀ Φ : (ObjectProperty.ofObj (fun i : Fin S.n × X ↦
      Point.ulift.{u, u + 1} (Scheme.pointSmallEtale (s i)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{u + 1}).map φ) := by
    rintro ⟨_, ⟨⟨k, x⟩⟩⟩
    change IsIso ((Point.ulift.{u, u + 1}
      (Scheme.pointSmallEtale (geomPt X x ≫ S.σ k))).sheafFiber.map φ)
    rw [NatIso.isIso_map_iff (S.sheafFiberIso k x)]
    change IsIso ((sf _).map ((restr (S.σ k)).map φ))
    infer_instance
  exact (hP.jointlyReflectIsomorphisms Ab.{u + 1}).isIso _

end SplitCover

end WeilConjectures.Etale
end

end
