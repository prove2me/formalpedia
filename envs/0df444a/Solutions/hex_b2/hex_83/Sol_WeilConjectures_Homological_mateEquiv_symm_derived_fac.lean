-- Prove2me | solution 1 for WeilConjectures.Homological.mateEquiv_symm_derived_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:47:18.029221+00:00
-- url     : https://prove2.me/submissions/1e4ad93b-86f8-4729-8f43-6f6868d780be

import Mathlib
import Theorems.hex_39.hex_95.Thm_WeilConjectures_Homological_mateEquiv_symm_app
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
# Solution of `WeilConjectures.Homological.mateEquiv_symm_derived_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry

namespace WeilConjectures.Homological

section MateComponent

variable {C D E F : Type*}
  [Category* C]
  [Category* D]
  [Category* E]
  [Category* F]
  {G : C ⥤ E}
  {H : D ⥤ F}
  {L₁ : C ⥤ D}
  {R₁ : D ⥤ C}
  {L₂ : E ⥤ F}
  {R₂ : F ⥤ E}

end MateComponent

section DerivedMate

variable {HY HY' HX HX' DY DY' DX DX' : Type*}
  [Category* HY] [Category* HY'] [Category* HX] [Category* HX']
  [Category* DY] [Category* DY'] [Category* DX] [Category* DX']
  {QY : HY ⥤ DY} {QY' : HY' ⥤ DY'} {QX : HX ⥤ DX} {QX' : HX' ⥤ DX'}
  {f : HY ⥤ HX} {f' : HY' ⥤ HX'} {gs : HX ⥤ HX'} {g : HX' ⥤ HX} {gs' : HY ⥤ HY'} {g' : HY' ⥤ HY}
  {Rf : DY ⥤ DX} {Rf' : DY' ⥤ DX'} {Lg : DX ⥤ DX'} {Rg : DX' ⥤ DX} {Lg' : DY ⥤ DY'}
  {Rg' : DY' ⥤ DY}
  (a' : gs' ⊣ g') (a : gs ⊣ g) (A' : Lg' ⊣ Rg') (A : Lg ⊣ Rg)
  (e : g' ⋙ f ⟶ f' ⋙ g) (E : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg)
  (uf : f ⋙ QX ⟶ QY ⋙ Rf) (uf' : f' ⋙ QX' ⟶ QY' ⋙ Rf')
  (ug : g ⋙ QX ⟶ QX' ⋙ Rg) (ug' : g' ⋙ QY ⟶ QY' ⋙ Rg')
  (p : QX ⋙ Lg ≅ gs ⋙ QX') (p' : QY ⋙ Lg' ≅ gs' ⋙ QY')

/-- Mates commute with passing to derived functors -/
theorem _root_.solution
    (hη : ∀ K : HY, A'.unit.app (QY.obj K) ≫ Rg'.map (p'.hom.app K) =
      QY.map (a'.unit.app K) ≫ ug'.app (gs'.obj K))
    (hε : ∀ M : HX', Lg.map (ug.app M) ≫ A.counit.app (QX'.obj M) =
      p.hom.app (g.obj M) ≫ QX'.map (a.counit.app M))
    (hE : ∀ N : HY', uf.app (g'.obj N) ≫ Rf.map (ug'.app N) ≫ E.app (QY'.obj N) =
      QX.map (e.app N) ≫ ug.app (f'.obj N) ≫ Rg.map (uf'.app N))
    (K : HY) :
    Lg.map (uf.app K) ≫ ((mateEquiv A' A).symm E).app (QY.obj K) =
      p.hom.app (f.obj K) ≫ QX'.map (((mateEquiv a' a).symm e).app K) ≫
        uf'.app (gs'.obj K) ≫ Rf'.map (p'.inv.app K) := by
  have hE' : E.app (Lg'.obj (QY.obj K)) =
      Rf.map (Rg'.map (p'.hom.app K)) ≫ E.app (QY'.obj (gs'.obj K)) ≫
        Rg.map (Rf'.map (p'.inv.app K)) := by
    have hn : Rf.map (Rg'.map (p'.hom.app K)) ≫ E.app (QY'.obj (gs'.obj K)) =
        E.app (Lg'.obj (QY.obj K)) ≫ Rg.map (Rf'.map (p'.hom.app K)) :=
      E.naturality (p'.hom.app K)
    rw [reassoc_of% hn, ← Rg.map_comp, ← Rf'.map_comp, Iso.hom_inv_id_app]
    simp
  have h1 : QX.map (f.map (a'.unit.app K)) ≫ uf.app (g'.obj (gs'.obj K)) =
      uf.app K ≫ Rf.map (QY.map (a'.unit.app K)) :=
    uf.naturality (a'.unit.app K)
  have hX : uf.app K ≫ Rf.map (A'.unit.app (QY.obj K)) ≫ Rf.map (Rg'.map (p'.hom.app K)) ≫
      E.app (QY'.obj (gs'.obj K)) =
      QX.map (f.map (a'.unit.app K) ≫ e.app (gs'.obj K)) ≫ ug.app (f'.obj (gs'.obj K)) ≫
        Rg.map (uf'.app (gs'.obj K)) := by
    rw [← Rf.map_comp_assoc, hη K, Rf.map_comp, Category.assoc, ← reassoc_of% h1,
      hE (gs'.obj K), QX.map_comp, Category.assoc]
  have hc : Lg.map (Rg.map (uf'.app (gs'.obj K) ≫ Rf'.map (p'.inv.app K))) ≫
      A.counit.app (Rf'.obj (Lg'.obj (QY.obj K))) =
      A.counit.app (QX'.obj (f'.obj (gs'.obj K))) ≫ uf'.app (gs'.obj K) ≫
        Rf'.map (p'.inv.app K) :=
    A.counit.naturality _
  have hp : Lg.map (QX.map (f.map (a'.unit.app K) ≫ e.app (gs'.obj K))) ≫
      p.hom.app (g.obj (f'.obj (gs'.obj K))) =
      p.hom.app (f.obj K) ≫ QX'.map (gs.map (f.map (a'.unit.app K) ≫ e.app (gs'.obj K))) :=
    p.hom.naturality _
  rw [mateEquiv_symm_app, mateEquiv_symm_app, hE']
  calc _ = Lg.map ((uf.app K ≫ Rf.map (A'.unit.app (QY.obj K)) ≫
            Rf.map (Rg'.map (p'.hom.app K)) ≫ E.app (QY'.obj (gs'.obj K))) ≫
            Rg.map (Rf'.map (p'.inv.app K))) ≫
          A.counit.app (Rf'.obj (Lg'.obj (QY.obj K))) := by
        simp only [Functor.map_comp, Category.assoc]
    _ = Lg.map (QX.map (f.map (a'.unit.app K) ≫ e.app (gs'.obj K))) ≫
          Lg.map (ug.app (f'.obj (gs'.obj K))) ≫
          Lg.map (Rg.map (uf'.app (gs'.obj K) ≫ Rf'.map (p'.inv.app K))) ≫
          A.counit.app (Rf'.obj (Lg'.obj (QY.obj K))) := by
        rw [hX]
        simp only [Functor.map_comp, Category.assoc]
    _ = Lg.map (QX.map (f.map (a'.unit.app K) ≫ e.app (gs'.obj K))) ≫
          (Lg.map (ug.app (f'.obj (gs'.obj K))) ≫
            A.counit.app (QX'.obj (f'.obj (gs'.obj K)))) ≫
          uf'.app (gs'.obj K) ≫ Rf'.map (p'.inv.app K) := by
        rw [hc]
        simp only [Category.assoc]
    _ = _ := by
        rw [hε, Category.assoc, reassoc_of% hp]
        simp only [Functor.map_comp, Category.assoc]

end DerivedMate

section EchangeDerive

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Abelian A] [Abelian B] [Abelian B'] [Abelian C]
  {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory B']
  [HasDerivedCategory C] [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives B']
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]

end EchangeDerive

section Quotient

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

end Quotient

section MateQuotient

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D}
  [L₁.Additive] [R₁.Additive] [L₂.Additive] [R₂.Additive] [G.Additive] [H.Additive]

end MateQuotient

end WeilConjectures.Homological
end

end
