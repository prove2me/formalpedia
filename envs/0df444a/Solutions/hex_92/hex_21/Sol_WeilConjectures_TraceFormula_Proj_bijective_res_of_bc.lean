-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.bijective_res_of_bc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:57:21.713344+00:00
-- url     : https://prove2.me/submissions/05a1281e-b282-4d11-984e-c338c08bdda3

import Mathlib
import Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.bijective_res_of_bc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Adj

variable {C D : Type*}
  [Category* C]
  [Category* D]
  [Preadditive C]
  [Preadditive D]
  {G : C ⥤ D}
  {F : D ⥤ C}
  [G.Additive]
  [F.Additive]
  {ι : Type*}
  {c : ComplexShape ι}

end Adj

section Free

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale Opposite

universe u

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

end Free

section Single

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive]

end Single

section Restrict

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

variable (T : SmallEtaleSite X) (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ)
  (J : CochainComplex (SmallEtaleAbelianSheaf Y') ℤ) (ρ : (cxPull g').obj I ⟶ J)

/-- Restriction is bijective when base change holds -/
theorem _root_.solution (hT : IsTerminal T) (d₁ d₂ : ℤ) [I.IsStrictlyGE d₁] [J.IsStrictlyGE d₂]
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)] [QuasiIso ρ]
    [QuasiIso (bcCx h I ≫ (cxPush f').map ρ)]
    (hX : Function.Bijective (mapHom (res g) (VT T) (Q.obj ((cxPush f).obj I)))) :
    Function.Bijective (mapHom (res g') (VT ((smallEtaleBaseChange f).obj T)) (Q.obj I)) := by
  have : IsIso (bcFree h T) := isIso_bcFree h T hT
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I d₁
  have : J.IsKInjective := CochainComplex.isKInjective_of_injective J d₂
  have : ∀ n, Injective (((cxPush f).obj I).X n) := fun n ↦ injective_pushforward f (I.X n)
  have : ∀ n, Injective (((cxPush f').obj J).X n) := fun n ↦ injective_pushforward f' (J.X n)
  have : CochainComplex.IsKInjective ((cxPush f).obj I) :=
    CochainComplex.isKInjective_of_injective _ d₁
  have : CochainComplex.IsKInjective ((cxPush f').obj J) :=
    CochainComplex.isKInjective_of_injective _ d₂
  have : IsIso (Q.map ρ) := (isIso_Q_map_iff_quasiIso _ ρ).2 inferInstance
  have : IsIso (Q.map (bcCx h I ≫ (cxPush f').map ρ)) :=
    (isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  let adjf := smallEtalePullbackPushforwardAdjunction f
  let adjf' := smallEtalePullbackPushforwardAdjunction f'

  let AX := freeSheaf (smallEtaleSiteTopology X) T
  let AY := freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T)
  let AX' := freeSheaf (smallEtaleSiteTopology X') ((smallEtaleBaseChange g).obj T)
  let AY' := freeSheaf (smallEtaleSiteTopology Y')
    ((smallEtaleBaseChange f').obj ((smallEtaleBaseChange g).obj T))
  let m := fun (a : (qt Y).obj (sg AY) ⟶ (qt Y).obj I) ↦ hoTrans adjf ((qt Y).map (eY T) ≫ a)
  have hm : Function.Bijective m :=
    (hoTrans_bijective adjf).comp (bijective_precomp ((qt Y).map (eY T)))
  let m' := fun (b : (qt Y').obj (sg AY') ⟶ (qt Y').obj J) ↦ hoTrans adjf' ((qt Y').map (eY' T) ≫ b)
  have hm' : Function.Bijective m' :=
    (hoTrans_bijective adjf').comp (bijective_precomp ((qt Y').map (eY' T)))

  let PA := fun (a : (qt Y).obj (sg AY) ⟶ (qt Y).obj I) ↦ (qt Y').map (sY0 h T) ≫
    ((smallEtalePullback g').mapHomotopyCategory (ComplexShape.up ℤ)).map a ≫ (qt Y').map ρ
  let PB := fun (w : (qt X).obj (sg AX) ⟶ (qt X).obj ((cxPush f).obj I)) ↦ (qt X').map (sX0 T) ≫
    ((smallEtalePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).map w ≫
      (qt X').map (bcCx h I ≫ (cxPush f').map ρ)
  have hQ3 : ∀ a, m' (PA a) = PB (m a) := by
    intro a
    obtain ⟨u, rfl⟩ := (qt Y).map_surjective a
    have e1 : m' (PA ((qt Y).map u)) = (qt X').map (cxHomEquiv adjf' _ _
        (eY' T ≫ sY0 h T ≫ (cxPull g').map u ≫ ρ)) := by
      rw [← hoTrans_map]
      simp only [m', PA, Functor.map_comp]
      rfl
    have e2 : PB (m ((qt Y).map u)) = (qt X').map (sX0 T ≫ (cxPull g).map
        (cxHomEquiv adjf _ _ (eY T ≫ u)) ≫ bcCx h I ≫ (cxPush f').map ρ) := by
      rw [Functor.map_comp, Functor.map_comp, ← mapHo_qt, ← hoTrans_map]
      simp only [PB, m, Functor.map_comp]
      rfl
    rw [e1, e2, leray_square_cx h T I J ρ u]

  let κX := fun (b : (res g).obj (VT T) ⟶ (res g).obj (Q.obj ((cxPush f).obj I))) ↦ (Q.map (sX0 T) ≫ (smallEtalePullback g).mapDerivedCategoryFactors.inv.app _) ≫ b ≫
    ((smallEtalePullback g).mapDerivedCategoryFactors.hom.app _ ≫ Q.map (bcCx h I ≫ (cxPush f').map ρ))
  have hκX : Function.Bijective κX := bijective_conj _ _
  let κY := fun (b : (res g').obj (VT ((smallEtaleBaseChange f).obj T)) ⟶
      (res g').obj (Q.obj I)) ↦ (Q.map (sY0 h T) ≫ (smallEtalePullback g').mapDerivedCategoryFactors.inv.app _) ≫ b ≫ ((smallEtalePullback g').mapDerivedCategoryFactors.hom.app I ≫ Q.map ρ)
  have hκY : Function.Bijective κY := bijective_conj _ _
  have hQ2 : κX ∘ mapHom (res g) (VT T) (Q.obj ((cxPush f).obj I)) ∘ toD = toD ∘ PB := by
    funext w
    obtain ⟨u, rfl⟩ := (qt X).map_surjective w
    have e : PB ((qt X).map u) =
        (qt X').map (sX0 T ≫ (cxPull g).map u ≫ bcCx h I ≫ (cxPush f').map ρ) := by
      simp only [PB, Functor.map_comp]
      rfl
    simp only [Function.comp_apply]
    rw [e, toD_map, toD_map]
    simp only [κX, mapHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, res_map_Q, Category.assoc,
      Iso.inv_hom_id_app_assoc, Functor.map_comp]
  have hQ1 : κY ∘ mapHom (res g') (VT ((smallEtaleBaseChange f).obj T)) (Q.obj I) ∘ toD =
      toD ∘ PA := by
    funext a
    obtain ⟨u, rfl⟩ := (qt Y).map_surjective a
    have e : PA ((qt Y).map u) = (qt Y').map (sY0 h T ≫ (cxPull g').map u ≫ ρ) := by
      simp only [PA, Functor.map_comp]
      rfl
    simp only [Function.comp_apply]
    rw [e, toD_map, toD_map]
    simp only [κY, mapHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, res_map_Q, Category.assoc,
      Iso.inv_hom_id_app_assoc, Functor.map_comp]
  have hPB : Function.Bijective PB := by
    rw [← (toD_bijective _ ((cxPush f').obj J)).of_comp_iff', ← hQ2]
    exact hκX.comp (hX.comp (toD_bijective _ _))
  have hPA : Function.Bijective PA := by
    rw [← hm'.of_comp_iff']
    have : m' ∘ PA = PB ∘ m := funext hQ3
    rw [this]
    exact hPB.comp hm
  have h1 : Function.Bijective (κY ∘ mapHom (res g') (VT ((smallEtaleBaseChange f).obj T))
      (Q.obj I) ∘ toD) := by
    rw [hQ1]; exact (toD_bijective _ J).comp hPA
  rw [hκY.of_comp_iff', Function.Bijective.of_comp_iff _ (toD_bijective _ I)] at h1
  exact h1

end Restrict

end WeilConjectures.TraceFormula.Proj
end

end
