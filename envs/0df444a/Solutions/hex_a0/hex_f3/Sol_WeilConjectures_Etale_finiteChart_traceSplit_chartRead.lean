-- Prove2me | solution 1 for WeilConjectures.Etale.finiteChart_traceSplit_chartRead
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T04:27:36.509479+00:00
-- url     : https://prove2.me/submissions/6e0971a2-34b4-48c5-8979-0ccdba966375

import Mathlib
import Definitions.hex_3b.hex_7a.Def_WeilConjectures_Etale_O4e8mtiotaHeavy2
import Theorems.hex_51.hex_24.Thm_WeilConjectures_Etale_shriekCompIso_id_right

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteChart_traceSplit_chartRead`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option Elab.async false

private theorem o4e8_shEq_app {U X : Scheme.{0}} {j j' : U ⟶ X} [Etale j] [Etale j'] (h : j = j')
    (A : SmallEtaleAbelianSheaf U) : (o4e8shEq h).hom.app A = eqToHom (by subst h; rfl) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_trCongr (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{0}} {d : ℕ} (T : GeneratorTraces ℓ (𝟙 X) d)
    {V : Scheme.{0}} {a₁ a₂ : V ⟶ X} [Etale a₁] [Etale a₂] (h : a₁ = a₂) (ν : ℕ) :
    T.tr a₁ ν = (compactH (𝟙 X) (2 * d)).map ((o4e8shEq h).hom.app (const V (Lam.{0} ℓ ν))) ≫ T.tr a₂ ν := by
  subst h
  rw [show (o4e8shEq (rfl : a₁ = a₁)).hom.app (const V (Lam.{0} ℓ ν)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_mtlCongr (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W P : Scheme.{0}} {f₁ f₂ : W ⟶ Spec (.of K)} {j₁ j₂ : W ⟶ P} [IsOpenImmersion j₁]
    [IsOpenImmersion j₂] (hj : j₁ = j₂) (p : P ⟶ Spec (.of K)) [IsProper p] (fac₁ : j₁ ≫ p = f₁)
    (fac₂ : j₂ ≫ p = f₂) (hc : LocallyProjective K p)
    (u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace W]
    (hu₁ : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f₁)
    (hu₂ : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f₂)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p) (ν : ℕ) :
    o4e8mtl ℓ hℓ d ({ P := P, j := j₁, p := p, fac := fac₁ } : Model f₁) hc u hu₁ a ha ν =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).map
          ((o4e8shEq hj).hom.app (const W (Lam.{0} ℓ ν))) ≫
        o4e8mtl ℓ hℓ d ({ P := P, j := j₂, p := p, fac := fac₂ } : Model f₂) hc u hu₂ a ha ν := by
  subst hj
  obtain rfl : f₁ = f₂ := fac₁.symm.trans fac₂
  rw [show (o4e8shEq (rfl : j₁ = j₁)).hom.app (const W (Lam.{0} ℓ ν)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp]

private theorem o4e8_mtlCongr2 (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (d : ℕ) {W P : Scheme.{0}} {f₁ f₂ : W ⟶ Spec (.of K)} (j : W ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (fac₁ : j ≫ p = f₁) (fac₂ : j ≫ p = f₂) (hc : LocallyProjective K p)
    {u₁ u₂ : W ⟶ Spec (.of (MvPolynomial (Fin d) K))} (h : u₁ = u₂)
    [Flat u₁] [LocallyOfFinitePresentation u₁] [LocallyQuasiFinite u₁]
    [Flat u₂] [LocallyOfFinitePresentation u₂] [LocallyQuasiFinite u₂]
    [TopologicalSpace.NoetherianSpace W]
    (hu₁ : u₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f₁)
    (hu₂ : u₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = f₂)
    (a : Model u₁) [IsFinite a.p] (ha : LocallyProjective K a.p) (afac : a.j ≫ a.p = u₂) (ν : ℕ) :
    o4e8mtl ℓ hℓ d ({ P := P, j := j, p := p, fac := fac₁ } : Model f₁) hc u₁ hu₁ a ha ν =
      o4e8mtl ℓ hℓ d ({ P := P, j := j, p := p, fac := fac₂ } : Model f₂) hc u₂ hu₂
        ({ P := a.P, j := a.j, p := a.p, fac := afac } : Model u₂) ha ν := by
  subst h
  obtain rfl : f₁ = f₂ := hu₁.symm.trans hu₂
  rfl

private theorem o4e8_eqAux {C : Type*} [Category C] {X Y Z : C} (a : Z ⟶ X) (p : X = Y) (q : Y = X) :
    a = ((a ≫ eqToHom p) ≫ 𝟙 Y) ≫ eqToHom q := by
  subst p
  simp

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_idCoh {X' T : Scheme.{0}} (v : X' ⟶ T) [Etale v] (A : SmallEtaleAbelianSheaf X') :
    (shriekIdIso T).hom.app ((shriek (v ≫ 𝟙 T)).obj A) =
      (shriek (𝟙 T)).map ((o4e8shEq (Category.comp_id v)).hom.app A) ≫ (shriekCompIso v (𝟙 T)).inv.app A := by
  have hinv : (shriekCompIso v (𝟙 T)).inv =
      (Functor.whiskerLeft (shriek v) (shriekIdIso T).hom ≫ (Functor.rightUnitor (shriek v)).hom) ≫
        eqToHom (by simp only [Category.comp_id]) := by
    rw [← cancel_epi (shriekCompIso v (𝟙 T)).hom, Iso.hom_inv_id, ← Category.assoc, shriekCompIso_id_right,
      eqToHom_trans, eqToHom_refl]
  rw [hinv, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app, ← Category.assoc, ← Category.assoc, (shriekIdIso T).hom.naturality, o4e8_shEq_app]
  simp only [Functor.id_map]
  exact o4e8_eqAux (C := SmallEtaleAbelianSheaf T) _ _ _

set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8_cbt (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) (d : ℕ)
    {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hp : LocallyProjective K p) (ι : W ⟶ U) [IsOpenImmersion ι] (D : ChartDatum K d j p ι) (ν : ℕ) :
    haveI : TopologicalSpace.NoetherianSpace W := D.noeth
    chartBaseTrace ℓ hℓ d j p hp ι D ν =
      (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology P) (2 * d)).map
          ((shriekCompIso ι j).inv.app (const W (Lam.{0} ℓ ν))) ≫
        o4e8mtl ℓ hℓ d (canonicalModel j p ι) hp D.u D.hu D.a D.ha ν := rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- The glued trace of $W'$ read through the restricted chart -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (d : ℕ) (T : GeneratorTraces ℓ (𝟙 X) d)
    (hT : ∀ ⦃W : Scheme.{0}⦄ (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι) (ν : ℕ),
      T.tr ι ν = chartBaseTrace ℓ hℓ d (𝟙 X) g hproj ι D ν) (ν : ℕ)
    {W W' : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (D : ChartDatum K d (𝟙 X) g ι) (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b]
    [TopologicalSpace.NoetherianSpace W']
    (a' : Model (b ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g)
    (hu' : (b ≫ D.u) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι' ≫ 𝟙 X ≫ g)
    (fac' : (𝟙 W' ≫ ι') ≫ g = b ≫ ι ≫ g)
    (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g) (afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ D.u) :
    T.tr (ι' ≫ 𝟙 X) ν = o4e8ψ ℓ ι' d ν ≫ o4e8mtι' ℓ hℓ d g hproj ι D ι' b a' ha' hu fac'' afac ν := by
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  haveI : IsFinite (openFiniteModel (𝟙 W') b).p := (inferInstance : IsFinite b)
  haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
  unfold o4e8mtι'
  have hj' : ι' ≫ 𝟙 X = 𝟙 W' ≫ ι' := by rw [Category.comp_id, Category.id_comp]
  have hT' := hT ι' { u := (b ≫ D.u : W' ⟶ Spec (.of (MvPolynomial (Fin d) K))), hu := hu', a := a', ha := ha' } ν
  have t4 : o4e8mtl ℓ hℓ d (canonicalModel (𝟙 X) g ι') hproj (b ≫ D.u) hu' a' ha' ν = _ :=
    o4e8_mtlCongr ℓ hℓ d hj' g (Category.assoc _ _ _) fac' hproj (b ≫ D.u) hu' (by rw [Category.assoc, hu]) a' ha' ν
  have t5 : o4e8mtl ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac' } : Model (b ≫ ι ≫ g)) hproj (b ≫ D.u) (by rw [Category.assoc, hu]) a' ha' ν = _ :=
    o4e8_mtlCongr2 ℓ hℓ d (𝟙 W' ≫ ι') g fac' fac'' hproj (by rw [Category.id_comp] : b ≫ D.u = (𝟙 W' ≫ b) ≫ D.u)
      (by rw [Category.assoc, hu]) (by rw [Category.assoc, hu]) a' ha' afac ν
  rw [o4e8_trCongr ℓ T (Category.comp_id ι') ν, hT', o4e8_cbt, t4, t5]
  unfold o4e8ψ
  rw [Functor.map_comp, o4e8_idCoh ι' (const W' (Lam.{0} ℓ ν)), Functor.map_comp]
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

end WeilConjectures.Etale
end

end
