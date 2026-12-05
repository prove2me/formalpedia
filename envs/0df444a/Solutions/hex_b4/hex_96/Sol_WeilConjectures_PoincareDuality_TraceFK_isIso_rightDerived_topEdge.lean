-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.isIso_rightDerived_topEdge
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:01.848839+00:00
-- url     : https://prove2.me/submissions/ff56e706-9a66-4afd-a458-7649f153bd0f

import Mathlib
import Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.isIso_rightDerived_topEdge`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian DerivedCategory
open WeilConjectures.TraceFormula.Additivity (rfMapTriangle rfMapTriangle_distinguished)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive] (P : A → Prop) (d : ℤ)

set_option backward.isDefEq.respectTransparency.types false in

/-- The top edge of a derived functor -/
theorem _root_.solution
    (hP : ∀ {X Y : A}, (X ≅ Y) → P X → P Y)
    (hsingle : ∀ (i : ℤ) (X : A), P X →
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A i).obj X)).IsLE (i + d))
    (K : DerivedCategory.Plus A) (e : ℤ)
    (hK : ∀ i, P ((DerivedCategory.Plus.homologyFunctor A i).obj
      (((DerivedCategory.Plus.TStructure.t (C := A)).truncLE (e - 1)).obj K))) :
    IsIso ((DerivedCategory.Plus.homologyFunctor B (e + d)).map
      (F.rightDerivedFunctorPlus.map (((DerivedCategory.Plus.TStructure.t (C := A)).truncGEπ e).app K))) := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  have he : e - 1 + 1 = e := by omega
  let T := (t.triangleLEGE (e - 1) e he).obj K
  let T' := (rfMapTriangle F).obj T
  let U := DerivedCategory.Plus.ι.mapTriangle.obj T'
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished _ _ he K
  have hU : U ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished T'
    (rfMapTriangle_distinguished F T hT)
  let L := (t.truncLE (e - 1)).obj K
  have : L.IsLE (e - 1) := inferInstanceAs (((t.truncLE (e - 1)).obj K).IsLE (e - 1))
  have hbound : (F.rightDerivedFunctorPlus.obj L).IsLE (e - 1 + d) :=
    rightDerived_isLE_of_cohomology F P d hP hsingle L (e - 1) hK
  have : (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj L)).IsLE (e - 1 + d) :=
    ((F.rightDerivedFunctorPlus.obj L).isLE_ι_obj_iff _).2 hbound
  let q := e + d
  let H := DerivedCategory.homologyFunctor B q
  have hz₀ : IsZero (H.obj U.obj₁) :=
    DerivedCategory.isZero_of_isLE (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj L))
      (e - 1 + d) q (by dsimp [q]; omega)
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor B (q + 1)).obj U.obj₁) :=
    DerivedCategory.isZero_of_isLE (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj L))
      (e - 1 + d) (q + 1) (by dsimp [q]; omega)
  have : Mono (H.map U.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff U hU q).2 (hz₀.eq_of_src _ _)
  have : Epi (H.map U.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU q (q + 1) rfl).2
      (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (H.map U.mor₂)

end WeilConjectures.PoincareDuality.TraceFK
end

end
