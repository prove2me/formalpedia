-- Prove2me | solution 1 for WeilConjectures.Etale.ColimDescent.exists_standardEtalePair_lift_of_isColimit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:42.550292+00:00
-- url     : https://prove2.me/submissions/ff34ce83-ca9b-49c8-a6f4-c6e24f45f4b2

import Mathlib
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ColimDescent.exists_standardEtalePair_lift_of_isColimit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace WeilConjectures.Etale.ColimDescent

universe u

variable {I : Type*} [Category I] [IsFiltered I] {F : I ⥤ CommRingCat.{u}} {c : Cocone F}
  [PreservesColimit F (forget CommRingCat.{u})]
  (hc : IsColimit c)

include hc

theorem _root_.solution (P : StandardEtalePair c.pt) :
    ∃ (i : I) (Q : StandardEtalePair (F.obj i)),
      Q.f.map (c.ι.app i).hom = P.f ∧ Q.g.map (c.ι.app i).hom = P.g := by
  obtain ⟨p₁, p₂, n, e⟩ := P.cond
  obtain ⟨i₀, f₀, hf₀m, hf₀⟩ := exists_monic_lift hc P.monic_f

  obtain ⟨i₁, g₁, hg₁, -⟩ := exists_poly_lift hc P.g
  obtain ⟨i₂, a₁, ha₁, -⟩ := exists_poly_lift hc p₁
  obtain ⟨i₃, a₂, ha₂, -⟩ := exists_poly_lift hc p₂
  let m := IsFiltered.max (IsFiltered.max i₀ i₁) (IsFiltered.max i₂ i₃)
  let u₀ : i₀ ⟶ m := IsFiltered.leftToMax _ _ ≫ IsFiltered.leftToMax _ _
  let u₁ : i₁ ⟶ m := IsFiltered.rightToMax _ _ ≫ IsFiltered.leftToMax _ _
  let u₂ : i₂ ⟶ m := IsFiltered.leftToMax _ _ ≫ IsFiltered.rightToMax _ _
  let u₃ : i₃ ⟶ m := IsFiltered.rightToMax _ _ ≫ IsFiltered.rightToMax _ _
  set f' := f₀.map (F.map u₀).hom
  set g' := g₁.map (F.map u₁).hom
  set b₁ := a₁.map (F.map u₂).hom
  set b₂ := a₂.map (F.map u₃).hom
  have hf' : f'.map (c.ι.app m).hom = P.f := by rw [map_map_poly, hf₀]
  have hg' : g'.map (c.ι.app m).hom = P.g := by rw [map_map_poly, hg₁]
  have hb₁ : b₁.map (c.ι.app m).hom = p₁ := by rw [map_map_poly, ha₁]
  have hb₂ : b₂.map (c.ι.app m).hom = p₂ := by rw [map_map_poly, ha₂]
  have key : (derivative f' * b₁ + f' * b₂).map (c.ι.app m).hom = (g' ^ n).map (c.ι.app m).hom := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, ← derivative_map, hf',
      hg', hb₁, hb₂, e]
  obtain ⟨j, f, hf⟩ := exists_map_poly_eq hc _ _ key
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, ← derivative_map] at hf
  refine ⟨j, ⟨f'.map (F.map f).hom, (hf₀m.map _).map _, g'.map (F.map f).hom,
    b₁.map (F.map f).hom, b₂.map (F.map f).hom, n, hf⟩, ?_, ?_⟩
  · dsimp only; rw [map_map_poly, hf']
  · dsimp only; rw [map_map_poly, hg']

end WeilConjectures.Etale.ColimDescent
end

end
