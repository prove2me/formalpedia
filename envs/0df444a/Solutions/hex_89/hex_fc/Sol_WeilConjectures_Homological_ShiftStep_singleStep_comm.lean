-- Prove2me | solution 1 for WeilConjectures.Homological.ShiftStep.singleStep_comm
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:25.350142+00:00
-- url     : https://prove2.me/submissions/04e76299-314d-4184-8034-f052b135b109

import Mathlib
import Theorems.hex_a4.hex_51.Thm_WeilConjectures_Homological_ShiftStep_singleStep_hom_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.ShiftStep.singleStep_comm`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace WeilConjectures.Homological

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] {Φ Ψ : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}

namespace ShiftStep

/-- Naturality of the one-step shifted identification -/
theorem _root_.solution (σΦ : ShiftStep Φ) (σΨ : ShiftStep Ψ) [IsIso σΦ] [IsIso σΨ] (N : A)
    (f : ∀ i : ℤ, Φ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N) ⟶
      Ψ.obj ((DerivedCategory.Plus.singleFunctor A i).obj N)) (i k : ℤ)
    (h : CompatAt σΦ σΨ ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)
      (Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).hom.app N) ≫ f i ≫
        Ψ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N))
      (f (i + 1))) :
    (DerivedCategory.Plus.homologyFunctor B k).map (f i) ≫ (σΨ.singleStep i k).hom.app N =
      (σΦ.singleStep i k).hom.app N ≫ (DerivedCategory.Plus.homologyFunctor B (k + 1)).map (f (i + 1)) := by
  have e1 : Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N) ≫
      Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).hom.app N) = 𝟙 _ := by
    rw [← Φ.map_comp, Iso.inv_hom_id_app, Φ.map_id]
  simp only [ShiftStep.CompatAt, Category.assoc] at h
  have h2 := Φ.map (((DerivedCategory.Plus.singleFunctors A).shiftIso 1 i (i + 1) (by omega)).inv.app N) ≫= h
  rw [reassoc_of% e1] at h2
  have h3 := congrArg (DerivedCategory.Plus.homologyFunctor B k).map h2
  simp only [Functor.map_comp] at h3
  have hn : (DerivedCategory.Plus.homologyFunctor B k).map ((f (i + 1))⟦(1 : ℤ)⟧') ≫
      ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 k (k + 1) (by omega)).hom.app
        (Ψ.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) =
      ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 k (k + 1) (by omega)).hom.app
        (Φ.obj ((DerivedCategory.Plus.singleFunctor A (i + 1)).obj N)) ≫
        (DerivedCategory.Plus.homologyFunctor B (k + 1)).map (f (i + 1)) :=
    ((DerivedCategory.Plus.homologyFunctor B 0).shiftIso 1 k (k + 1) (by omega)).hom.naturality _
  rw [singleStep_hom_app, singleStep_hom_app]
  simp only [Category.assoc]
  rw [reassoc_of% h3, hn]

end ShiftStep

end WeilConjectures.Homological
end

end
