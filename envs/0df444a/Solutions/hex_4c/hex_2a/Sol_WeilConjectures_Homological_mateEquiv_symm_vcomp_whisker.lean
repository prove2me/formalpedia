-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_symm_vcomp_whisker
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:36:01.505679+00:00
-- url     : https://prove2.me/submissions/1aaf7f34-3875-4e9a-b347-f22ae0faaaa1

import Mathlib
import Theorems.hex_97.hex_59.Thm_WeilConjectures_Homological_mateEquiv_whiskerBottom
import Theorems.hex_e1.hex_0f.Thm_WeilConjectures_Homological_mateEquiv_whiskerTop
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.mateEquiv_symm_vcomp_whisker`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

section MateWhisker

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]

end MateWhisker

section MateVComp

open TwoSquare

variable {A₁ A₂ B₁ B₂ C₁ C₂ : Type*} [Category* A₁] [Category* A₂] [Category* B₁]
  [Category* B₂] [Category* C₁] [Category* C₂]
  {Lx : A₂ ⥤ A₁} {Rx : A₁ ⥤ A₂} {Ly : B₂ ⥤ B₁} {Ry : B₁ ⥤ B₂} {Lz : C₂ ⥤ C₁} {Rz : C₁ ⥤ C₂}
  (adjx : Lx ⊣ Rx) (adjy : Ly ⊣ Ry) (adjz : Lz ⊣ Rz)
  {Pr : A₂ ⥤ B₂} {Pq : B₂ ⥤ C₂} {Prq : A₂ ⥤ C₂} {Pr' : A₁ ⥤ B₁} {Pq' : B₁ ⥤ C₁}
  {Prq' : A₁ ⥤ C₁}

/-- Mates of vertically pasted squares, with whiskering by composition isomorphisms -/
theorem _root_.solution (e₁ : TwoSquare Rx Pr' Pr Ry) (e₂ : TwoSquare Ry Pq' Pq Rz)
    (e : TwoSquare Rx Prq' Prq Rz) (c : Prq ⟶ Pr ⋙ Pq) (c' : Prq' ⟶ Pr' ⋙ Pq')
    (h : (e₁ ≫ᵥ e₂).whiskerRight c = e.whiskerLeft c') :
    ((mateEquiv adjx adjy).symm e₁ ≫ₕ (mateEquiv adjy adjz).symm e₂).whiskerTop c =
      ((mateEquiv adjx adjz).symm e).whiskerBottom c' := by
  apply (mateEquiv adjx adjz).injective
  rw [mateEquiv_whiskerTop, mateEquiv_whiskerBottom, mateEquiv_vcomp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h

end MateVComp

section Pseudofunctor

universe u v w w'

variable {S : Type u} [Category.{v} S] {D : S → Type w} [∀ X, Category.{w'} (D X)]
  (P : ∀ {X Y : S}, (X ⟶ Y) → (D X ⥤ D Y))
  (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P (f ≫ g) ≅ P f ⋙ P g)

variable {P c}

end Pseudofunctor

end WeilConjectures.Homological

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

namespace WeilConjectures.Etale

open WeilConjectures.Homological

variable {X' X Y' Y Z' Z : Scheme.{0}}
  {g : Z' ⟶ Z}

end WeilConjectures.Etale
end

end
