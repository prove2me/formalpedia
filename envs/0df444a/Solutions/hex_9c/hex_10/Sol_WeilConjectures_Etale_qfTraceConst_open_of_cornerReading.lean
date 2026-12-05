-- Prove2me | solution 1 for WeilConjectures.Etale.qfTraceConst_open_of_cornerReading
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T13:05:07.912262+00:00
-- url     : https://prove2.me/submissions/9f0b9c48-6852-425e-8f7f-7b28a1d82d57

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Theorems.hex_98.hex_19.Thm_WeilConjectures_Etale_forgetSupport_comp
import Theorems.hex_c8.hex_d3.Thm_WeilConjectures_Etale_supportedTrace_eq_of_ambient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.qfTraceConst_open_of_cornerReading`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

open WeilConjectures.Etale.TraceFlat (supportedTrace supportedToAmbient)

private theorem r2_cc {C : Type*} [Category C] {A B Z : C} {f f' : A ⟶ B} {g g' : B ⟶ Z} (h1 : f = f')
    (h2 : g = g') : f ≫ g = f' ≫ g' := by rw [h1, h2]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private noncomputable def r2m₀ {W X P T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (j : X ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ T) :
    smallEtalePullback ((ι ≫ j) ≫ p) ⋙ shriek (ι ≫ j) ⟶ smallEtalePullback (j ≫ p) ⋙ shriek j :=
  Functor.whiskerRight (eqToHom (congrArg smallEtalePullback (Category.assoc ι j p)) ≫
      (smallEtalePullbackComp ι (j ≫ p)).hom) (shriek (ι ≫ j)) ≫
    Functor.whiskerLeft (smallEtalePullback (j ≫ p) ⋙ smallEtalePullback ι) (shriekCompIso ι j).hom ≫
    (Functor.associator (smallEtalePullback (j ≫ p)) (smallEtalePullback ι) (shriek ι ⋙ shriek j)).hom ≫
    Functor.whiskerLeft (smallEtalePullback (j ≫ p))
      ((Functor.associator (smallEtalePullback ι) (shriek ι) (shriek j)).inv ≫
        Functor.whiskerRight (Functor.whiskerRight (restrIsoPullback ι).inv (shriek ι) ≫ (shriekAdj ι).counit)
          (shriek j) ≫ (shriek j).leftUnitor.hom)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem r2_inner {W X P T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (j : X ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ T) (u : X ⟶ T) (fac : j ≫ p = u) {uW : W ⟶ T} (facW : (ι ≫ j) ≫ p = uW)
    (L : Ab.{1}) :
    (shriekCompIso ι j).hom.app ((Const W).obj L) ≫
        (shriek j).map ((openCounitConst ι).app L ≫ (smallEtalePullbackConstantIso u).inv.app L ≫
          (eqToHom (congrArg smallEtalePullback fac.symm)).app ((Const T).obj L)) =
      (shriek (ι ≫ j)).map ((smallEtalePullbackConstantIso uW).inv.app L ≫
          (eqToHom (congrArg smallEtalePullback facW.symm)).app ((Const T).obj L)) ≫
        (r2m₀ ι j p).app ((Const T).obj L) := by
  subst fac
  obtain rfl : uW = ι ≫ j ≫ p := facW.symm.trans (Category.assoc _ _ _)
  have hc := congrArg (fun e => e.inv.app L) (smallEtalePullbackConstantIso_comp ι (j ≫ p))
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.comp_id, Category.assoc, Functor.comp_obj] at hc
  have nS := (shriekCompIso ι j).hom.naturality ((smallEtalePullbackConstantIso (ι ≫ j ≫ p)).inv.app L ≫
    (smallEtalePullbackComp ι (j ≫ p)).hom.app ((Const T).obj L))
  have nC := (shriekAdj ι).counit.naturality ((smallEtalePullbackConstantIso (j ≫ p)).inv.app L)
  have nR := (restrIsoPullback ι).inv.naturality ((smallEtalePullbackConstantIso (j ≫ p)).inv.app L)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, Category.assoc] at nS nC nR
  simp only [r2m₀, openCounitConst, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp, Category.comp_id, Functor.comp_obj, eqToHom_refl, NatTrans.id_app, Functor.map_comp,
    Category.assoc, CategoryTheory.Functor.map_id]
  rw [reassoc_of% nS]
  have hc' := congrArg (fun t => (shriek j).map ((shriek ι).map t)) hc
  have nR' := congrArg (fun t => (shriek j).map ((shriek ι).map t)) nR
  have nC' := congrArg (fun t => (shriek j).map t) nC
  simp only [Functor.map_comp, Category.assoc] at hc' nR' nC'
  rw [reassoc_of% hc', reassoc_of% nR', reassoc_of% nC']
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem r2_kappa (ℓ : ℕ) [Fact ℓ.Prime] {W X : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (ν : ℕ) :
    (((higherDirectImageZeroIso (𝟙 X) ≪≫ smallEtalePushforwardId X).inv.app
          ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν)) :
        (shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν) ⟶ (higherDirectImage (𝟙 X) 0).obj ((shriek ι).obj
          ((CurveTr.Dsh ℓ W).obj ν))) :
        (shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν) ⟶ (RfShriek.higher ι (𝟙 X) (2 * 0)).obj ((CurveTr.Dsh ℓ W).obj ν)) ≫
      (openCounitLevels ℓ ι).app ν = (openCounitConst ι).app ((CurveTr.Lseq ℓ).obj ν) := by
  simp [openCounitLevels]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem r2_sigma {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f] (c : Model f)
    [IsFinite c.p] (L : Ab.{1}) :
    (qfTraceConst c).app L = (higher c 0).map ((smallEtalePullbackConstantIso f).inv.app L) ≫
      (qfTrace c).app ((Const Y).obj L) := by
  simp [qfTraceConst]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem r2_qf {X Y : Scheme.{0}} {f : X ⟶ Y} [Flat f] [LocallyOfFinitePresentation f] (c : Model f)
    [IsFinite c.p] [Flat (c.j ≫ c.p)] [LocallyOfFinitePresentation (c.j ≫ c.p)] (G : SmallEtaleAbelianSheaf Y) :
    (qfTrace c).app G = (higher c 0).map ((eqToHom (congrArg smallEtalePullback c.fac.symm)).app G) ≫
      (higherDirectImageZeroIso c.p).hom.app ((shriek c.j).obj ((smallEtalePullback (c.j ≫ c.p)).obj G)) ≫
        (supportedTrace c.j c.p).app G := by
  simp [qfTrace]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem r2_inner_rfl {W X P T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι] (j : X ⟶ P)
    [IsOpenImmersion j] (p : P ⟶ T) (u : X ⟶ T) (fac : j ≫ p = u) (L : Ab.{1}) :
    (shriekCompIso ι j).hom.app ((Const W).obj L) ≫
        (shriek j).map ((openCounitConst ι).app L ≫ (smallEtalePullbackConstantIso u).inv.app L ≫
          (eqToHom (congrArg smallEtalePullback fac.symm)).app ((Const T).obj L)) =
      (shriek (ι ≫ j)).map ((smallEtalePullbackConstantIso ((ι ≫ j) ≫ p)).inv.app L) ≫
        (r2m₀ ι j p).app ((Const T).obj L) := by
  have h := r2_inner ι j p u fac (rfl : (ι ≫ j) ≫ p = (ι ≫ j) ≫ p) L
  rw [eqToHom_refl, NatTrans.id_app] at h
  erw [Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private noncomputable def r2qfE {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    smallEtalePullback (j ≫ p) ⋙ RfShriek.higher j p 0 ⟶ 𝟭 _ :=
  (Functor.whiskerLeft (smallEtalePullback (j ≫ p))
      (Functor.whiskerLeft (shriek j) (higherDirectImageZeroIso p).hom)) ≫
    (Functor.associator _ _ _).inv ≫ supportedTrace j p

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private noncomputable def r2qfcE {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    Const W ⋙ RfShriek.higher j p 0 ⟶ Const T :=
  (Functor.isoWhiskerRight (smallEtalePullbackConstantIso (j ≫ p)).symm (RfShriek.higher j p 0)).hom ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (Const T) (r2qfE j p) ≫
    (Functor.rightUnitor _).hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem r2_qfE_eq {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    qfTrace (⟨P, j, p, rfl⟩ : Model (j ≫ p)) = r2qfE j p := by
  unfold qfTrace
  rw [eqToHom_refl, Functor.whiskerRight_id', Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem r2_qfcE_eq {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] :
    qfTraceConst (⟨P, j, p, rfl⟩ : Model (j ≫ p)) = r2qfcE j p := by
  unfold qfTraceConst
  rw [r2_qfE_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem r2_qfcE_app {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (L : Ab.{1}) :
    (r2qfcE j p).app L = (RfShriek.higher j p 0).map ((smallEtalePullbackConstantIso (j ≫ p)).inv.app L) ≫
      (r2qfE j p).app ((Const T).obj L) := by
  simp [r2qfcE]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem r2_qfE_app {W P T : Scheme.{0}} (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ T) [IsProper p]
    [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (G : SmallEtaleAbelianSheaf T) :
    (r2qfE j p).app G =
      (higherDirectImageZeroIso p).hom.app ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj G)) ≫
        (supportedTrace j p).app G := by
  simp [r2qfE]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem r2_cleanE {W X T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    [Flat ((ι ≫ a.j) ≫ a.p)] [LocallyOfFinitePresentation ((ι ≫ a.j) ≫ a.p)] (L : Ab.{1}) :
    (higherDirectImage a.p 0).map ((shriekCompIso ι a.j).hom.app ((Const W).obj L)) ≫
        (RfShriek.higher a.j a.p 0).map ((openCounitConst ι).app L) ≫ (qfTraceConst a).app L =
      (r2qfcE (ι ≫ a.j) a.p).app L := by
  haveI : Flat (a.j ≫ a.p) := by rw [a.fac]; infer_instance
  haveI : LocallyOfFinitePresentation (a.j ≫ a.p) := by rw [a.fac]; infer_instance
  have hm : Functor.whiskerRight (r2m₀ ι a.j a.p) (smallEtalePushforward a.p) ≫ supportedToAmbient a.j a.p =
      supportedToAmbient (ι ≫ a.j) a.p := by
    simp only [supportedToAmbient]
    rw [forgetSupport_comp, Functor.whiskerRight_comp]
    rfl
  have hS := supportedTrace_eq_of_ambient a.j (ι ≫ a.j) a.p _ hm
  rw [r2_sigma, r2_qf, r2_qfcE_app, r2_qfE_app, hS, NatTrans.comp_app, Functor.whiskerRight_app]
  have nH := (higherDirectImageZeroIso a.p).hom.naturality ((r2m₀ ι a.j a.p).app ((Const T).obj L))
  have hI := congrArg (higherDirectImage a.p 0).map (r2_inner_rfl ι a.j a.p u a.fac L)
  simp only [Functor.map_comp, Category.assoc] at hI
  rw [← reassoc_of% nH]
  have h2 := congrArg (fun t => t ≫ (higherDirectImageZeroIso a.p).hom.app
      ((shriek a.j).obj ((smallEtalePullback (a.j ≫ a.p)).obj ((Const T).obj L))) ≫
        (supportedTrace a.j a.p).app ((Const T).obj L)) hI
  simp only [Category.assoc] at h2
  exact h2

set_option backward.isDefEq.respectTransparency.types false in

/-- Degree-zero trace of a finite model along an open immersion, with the corner already read -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {W X T : Scheme.{0}} (ι : W ⟶ X) [IsOpenImmersion ι]
    {u : X ⟶ T} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ T} [Flat uW] [LocallyOfFinitePresentation uW] (pf : (ι ≫ a.j) ≫ a.p = uW)
    (τ : Const W ⋙ RfShriek.higher (ι ≫ a.j) a.p 0 ⟶ Const T)
    (hτ : τ = qfTraceConst ({ P := a.P, j := ι ≫ a.j, p := a.p, fac := pf } : Model uW)) (ν : ℕ)
    (E : (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶
      (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher a.j a.p (2 * 0)).obj ν)
    (hE : E = (higherDirectImage a.p (2 * (0 + 0))).map ((shriekCompIso ι a.j).hom.app ((CurveTr.Dsh ℓ W).obj ν)) ≫
        (RfShriek.higher a.j a.p (2 * 0)).map
          (((higherDirectImageZeroIso (𝟙 X) ≪≫ smallEtalePushforwardId X).inv.app
                ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν)) :
              (shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν) ⟶
                (higherDirectImage (𝟙 X) 0).obj ((shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν))) :
            (shriek ι).obj ((CurveTr.Dsh ℓ W).obj ν) ⟶
              (RfShriek.higher ι (𝟙 X) (2 * 0)).obj ((CurveTr.Dsh ℓ W).obj ν))) :
    E ≫ (RfShriek.higher a.j a.p (2 * 0)).map ((openCounitLevels ℓ ι).app ν) ≫
          ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
            (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
      (τ.app ((CurveTr.Lseq ℓ).obj ν) :
        (CurveTr.Dsh ℓ W ⋙ RfShriek.higher (ι ≫ a.j) a.p (2 * (0 + 0))).obj ν ⟶ _) := by
  subst pf
  rw [r2_qfcE_eq (ι ≫ a.j) a.p] at hτ
  subst hτ
  subst hE
  rw [Category.assoc, ← Functor.map_comp_assoc, r2_kappa ℓ ι ν]
  refine Eq.trans ?_ ((r2_cleanE ι a ((CurveTr.Lseq ℓ).obj ν)).trans ?_)
  · refine r2_cc ?_ ?_
    · rfl
    refine r2_cc ?_ ?_
    · rfl
    rfl
  · rfl

end WeilConjectures.Etale
end

end
