-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:59.422155+00:00
-- url     : https://prove2.me/submissions/b6c6d9d2-5dca-466a-99b3-437df1d1a4ca

import Mathlib
import Definitions.hex_b5.hex_9a.Def_WeilConjectures_TraceFormula_ProjBCQuasiIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.higherDirectImageBaseChange_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section Pi0

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [G.PreservesHomology]

end Pi0

section Zero

variable {X Y X' Y' : Scheme.{u}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
  {F : SmallEtaleAbelianSheaf Y}
  (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

omit R R' ψ in

/-- Base change in degree zero -/
theorem _root_.solution :
    higherDirectImageBaseChange h 0 F ≫
        (higherDirectImageZeroIso f').hom.app ((smallEtalePullback g').obj F) =
      (smallEtalePullback g).map ((higherDirectImageZeroIso f).hom.app F) ≫ (bcMap h).app F := by
  apply ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, higherDirectImageBaseChange]
  conv_lhs => rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  apply ((sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{u + 1}).homEquiv _ _).injective
  ext U x
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  simp only [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, Functor.map_comp]
  erw [toPush_apply h 0 F U.unop, zeroIso_apply f' _ (relHBaseChange h 0 F U.unop (Ext.mk₀ s)),
    zeroIso_apply f U (Ext.mk₀ s)]
  rw [relHBaseChange_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  have h₀ : ∀ {A B : SmallEtaleAbelianSheaf Y'} (t : A ⟶ B), Ext.homEquiv₀ (Ext.mk₀ t) = t :=
    fun t ↦ Ext.homEquiv₀.apply_symm_apply t
  have h₀' : ∀ {A B : SmallEtaleAbelianSheaf Y} (t : A ⟶ B), Ext.homEquiv₀ (Ext.mk₀ t) = t :=
    fun t ↦ Ext.homEquiv₀.apply_symm_apply t
  simp only [extFreeZeroEquiv, Equiv.trans_apply, h₀, h₀']
  rw [bcFree, Category.assoc, homFreeSheafEquiv_naturality]
  erw [homFreeSheafEquiv_pullbackFreeIso_inv]
  exact bcMap_transpose_apply h F U.unop _

end Zero

section Int

variable {X Y X' Y' : Scheme.{0}}
  {f : Y ⟶ X}
  {g : X' ⟶ X}
  {f' : Y' ⟶ X'}
  {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)
  {F : SmallEtaleAbelianSheaf Y}
  (R : InjectiveResolution F)
  (R' : InjectiveResolution ((smallEtalePullback g').obj F))
  (ψ : ((smallEtalePullback g').mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)

end Int

end WeilConjectures.TraceFormula.Proj
end

end
