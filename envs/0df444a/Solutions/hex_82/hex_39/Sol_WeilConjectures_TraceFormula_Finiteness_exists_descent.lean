-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_descent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:54.398745+00:00
-- url     : https://prove2.me/submissions/8cfa6911-fc9d-4283-9b3d-bcb79a9d913d

import Mathlib
import Definitions.hex_e5.hex_3c.Def_WeilConjectures_TraceFormula_FinitenessCdFieldDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_descent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K] (A B : Type) [Field A] [Field B] [Algebra K A] [Algebra K B]
  [Algebra A B] [IsScalarTower K A B] [FiniteDimensional K A] [FiniteDimensional K B]
  [Algebra.IsSeparable K A] [Algebra.IsSeparable K B]

variable [FiniteDimensional A B] [IsGalois A B]

/-- Galois-invariant sections descend -/
theorem _root_.solution (H : SmallEtaleAbelianSheaf (SpecK K))
    (a : ToType (H.obj.obj (op (etaleObj K B))))
    (ha : ∀ τ : Gal(B/A), H.obj.map (autHom K A B τ).op a = a) :
    ∃ b : ToType (H.obj.obj (op (etaleObj K A))), H.obj.map (etaleHom K A B).op b = a := by
  have hH := (isSheaf_forget H) _ (ofArrows_etaleHom_mem K A B)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hH
  let 𝒰 := galoisFamily K A B
  let σ := σ₂ K A B

  have hproj : H.obj.map (Cech.proj 𝒰 σ 0).op a = H.obj.map (Cech.proj 𝒰 σ 1).op a := by
    refine (bijective_sheet K A B 1 σ H).1 (funext fun g ↦ ?_)
    change H.obj.map (sheet K A B 1 σ g.down).op (H.obj.map (Cech.proj 𝒰 σ 0).op a) =
      H.obj.map (sheet K A B 1 σ g.down).op (H.obj.map (Cech.proj 𝒰 σ 1).op a)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, sheet_proj, sheet_proj]
    have h0 : Fin.partialProd g.down (0 : Fin 2) = 1 := Fin.partialProd_zero _
    have h1 : Fin.partialProd g.down (1 : Fin 2) = g.down 0 := by
      have := Fin.partialProd_succ g.down (0 : Fin 1)
      simpa using this
    rw [h0, h1]
    exact (ha 1).trans (ha (g.down 0)).symm
  have hcomp : Presieve.Arrows.Compatible (H.obj ⋙ forget AddCommGrpCat)
      (fun _ : PUnit.{1} ↦ etaleHom K A B) (fun _ ↦ a) := by
    rintro ⟨⟩ ⟨⟩ Z gi gj hij
    have hw : ∀ k : Fin 2, (if k = 0 then gi else gj) ≫ etaleHom K A B = gi ≫ etaleHom K A B := by
      intro k
      by_cases hk : k = 0
      · simp only [hk, if_true]
      · simp only [hk, if_false]
        exact hij.symm
    let l : Z ⟶ Cech.nerve 𝒰 σ :=
      WidePullback.lift (gi ≫ etaleHom K A B) (fun k : Fin 2 ↦ if k = 0 then gi else gj) hw
    have hl0 : l ≫ Cech.proj 𝒰 σ 0 = gi :=
      (WidePullback.lift_π (arrows := Cech.arr 𝒰 σ) _ _ hw 0).trans (if_pos rfl)
    have hl1 : l ≫ Cech.proj 𝒰 σ 1 = gj :=
      (WidePullback.lift_π (arrows := Cech.arr 𝒰 σ) _ _ hw 1).trans (if_neg (by decide))
    have e : ∀ g' : Cech.nerve 𝒰 σ ⟶ etaleObj K B,
        H.obj.map (l ≫ g').op a = H.obj.map l.op (H.obj.map g'.op a) := fun g' ↦ by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    change H.obj.map gi.op a = H.obj.map gj.op a
    calc H.obj.map gi.op a = H.obj.map (l ≫ Cech.proj 𝒰 σ 0).op a := by rw [hl0]; rfl
      _ = H.obj.map l.op (H.obj.map (Cech.proj 𝒰 σ 0).op a) := e _
      _ = H.obj.map l.op (H.obj.map (Cech.proj 𝒰 σ 1).op a) := by rw [hproj]
      _ = H.obj.map (l ≫ Cech.proj 𝒰 σ 1).op a := (e _).symm
      _ = H.obj.map gj.op a := by rw [hl1]; rfl
  obtain ⟨b, hb, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hH (fun _ ↦ a) hcomp
  exact ⟨b, hb ⟨⟩⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
