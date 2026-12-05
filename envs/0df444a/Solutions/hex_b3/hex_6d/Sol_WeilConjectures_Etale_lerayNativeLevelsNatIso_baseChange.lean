-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNativeLevelsNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:11.84211+00:00
-- url     : https://prove2.me/submissions/626f0bb6-7664-42b8-a632-177cc092e228

import Mathlib
import Definitions.hex_73.hex_0a.Def_WeilConjectures_Etale_LerayNativeLevelsNatIsoBaseChangeDefs
import Definitions.hex_79.hex_4a.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevelsHeavy
import Theorems.hex_e4.hex_99.Thm_WeilConjectures_Etale_higherShriekBaseChange_app_eq_derived
import Theorems.hex_8d.hex_dc.Thm_WeilConjectures_Etale_lerayConstantLevelsNatIso_baseChange
import Theorems.hex_b3.hex_c3.Thm_WeilConjectures_Homological_plusSquareIso_single

attribute [local instance] WeilConjectures.Etale.bc5eShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNativeLevelsNatIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.o3bc5gDefShriekLimits

variable {X P S X' P' S' : Scheme.{0}} {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S}
  {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {vX : X' ⟶ X} {vP : P' ⟶ P} {v : S' ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
theorem lerayShriekBaseChange_app (hj : IsPullback vX j' j vP) (wP : vP ≫ p = p' ≫ v)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (lerayShriekBaseChange hj wP).app K =
      (derivedBaseChange wP).app ((pullPlus (shriek j)).obj K) ≫
        (derivedPush p').map ((shriekBaseChangePlus hj).hom.app K) := by
  simp [lerayShriekBaseChange]
  erw [Category.comp_id]
  rfl

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekAb lerayConstantLevelsNatIso lerayNativeLevelsNatIso derivedShriekHigher shriekHigherNatIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.PoincareDuality (CurveTr.Dsh CurveTr.Lseq)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private theorem sq_abstract {𝒞 ℬ : Type*} [Category* 𝒞] [Category* ℬ] (S : ℬ ⥤ 𝒞) {A B C D G : 𝒞}
    {t z' : ℬ} (P : A ≅ B) (x : B ⟶ C) (y : C ⟶ S.obj t) (z : A ⟶ D) (ε : D ≅ G) (s : t ≅ z')
    (hG : G = S.obj z') (E2 : P.hom ≫ x ≫ y = z ≫ ε.hom ≫ eqToHom hG ≫ S.map s.inv) :
    P.inv ≫ z = x ≫ y ≫ S.map s.hom ≫ eqToHom hG.symm ≫ ε.inv := by
  subst hG
  simp only [eqToHom_refl, Category.id_comp] at E2 ⊢
  rw [← cancel_epi P.hom, Iso.hom_inv_id_assoc, reassoc_of% E2, ← S.map_comp_assoc, s.inv_hom_id, S.map_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in

private theorem beta_eq {U P Y U' P' Y' : Scheme.{0}} {j : U ⟶ P} {p : P ⟶ Y} {j' : U' ⟶ P'} {p' : P' ⟶ Y'}
    [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (n : ℤ) (F : SmallEtaleAbelianSheaf U) :
    (exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
        ((smallEtalePushforward p).rightDerivedFunctorPlus.obj ((pullPlus (shriek j)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((derivedBaseChange hP.w).app ((pullPlus (shriek j)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
          (smallEtalePushforward p').rightDerivedFunctorPlus.map
            ((pullPlus (smallEtalePullback i)).map ((exactPlusSingleNatIso (shriek j) 0).hom.app F) ≫
              (exactPlusSingleNatIso (smallEtalePullback i) 0).hom.app ((shriek j).obj F) ≫
                (DerivedCategory.Plus.singleFunctor _ 0).map
                  ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
                  (exactPlusSingleNatIso (shriek j') 0).inv.app ((smallEtalePullback u).obj F))) =
    (exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
        ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((lerayShriekBaseChange hJ hP.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
          (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F)) := by
  have e2 := plusSquareIso_single (shriekCartesianIso j i u j' hJ).symm 0 F
  have hσ : (shriekBaseChangePlus hJ).hom = (plusSquareIso (shriekCartesianIso j i u j' hJ).symm).inv := rfl
  have hsq := sq_abstract (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P') 0)
    ((plusSquareIso (shriekCartesianIso j i u j' hJ).symm).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F))
    ((pullPlus (smallEtalePullback i)).map ((exactPlusSingleNatIso (shriek j) 0).hom.app F))
    ((exactPlusSingleNatIso (smallEtalePullback i) 0).hom.app ((shriek j).obj F))
    ((pullPlus (shriek j')).map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F))
    ((exactPlusSingleNatIso (shriek j') 0).app ((smallEtalePullback u).obj F))
    ((shriekCartesianIso j i u j' hJ).app F) rfl
    (by simpa only [Iso.app_hom, Iso.app_inv, Iso.symm_hom, eqToHom_refl, Category.id_comp] using e2)
  simp only [eqToHom_refl, Category.id_comp, Iso.app_hom, Iso.app_inv] at hsq
  have hL : (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F) =
      (derivedPush p').map ((pullPlus (shriek j')).map
        ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F)) := rfl
  rw [lerayShriekBaseChange_app, hL, hσ, Category.assoc, ← Functor.map_comp, hsq]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem beta_eq_assoc {U P Y U' P' Y' : Scheme.{0}} {j : U ⟶ P} {p : P ⟶ Y} {j' : U' ⟶ P'}
    {p' : P' ⟶ Y'} [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (n : ℤ) (F : SmallEtaleAbelianSheaf U)
    {Z : SmallEtaleAbelianSheaf Y'}
    (h : (DerivedCategory.Plus.homologyFunctor _ n).obj ((lerayShriekAb j' p').obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((smallEtalePullback u).obj F))) ⟶ Z) :
    (exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
        ((smallEtalePushforward p).rightDerivedFunctorPlus.obj ((pullPlus (shriek j)).obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((derivedBaseChange hP.w).app ((pullPlus (shriek j)).obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
          (smallEtalePushforward p').rightDerivedFunctorPlus.map
            ((pullPlus (smallEtalePullback i)).map ((exactPlusSingleNatIso (shriek j) 0).hom.app F) ≫
              (exactPlusSingleNatIso (smallEtalePullback i) 0).hom.app ((shriek j).obj F) ≫
                (DerivedCategory.Plus.singleFunctor _ 0).map
                  ((shriekCartesianIso j i u j' hJ).hom.app F) ≫
                  (exactPlusSingleNatIso (shriek j') 0).inv.app ((smallEtalePullback u).obj F))) ≫ h =
    ((exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
        ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map
        ((lerayShriekBaseChange hJ hP.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≫
          (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F))) ≫ h := by
  rw [← beta_eq hJ hP n F, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem beta_naturality {U P Y U' P' Y' : Scheme.{0}} {j : U ⟶ P} {p : P ⟶ Y} {j' : U' ⟶ P'}
    {p' : P' ⟶ Y'} [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (wP : i ≫ p = p' ≫ v) (n : ℤ) {F₁ F₂ : SmallEtaleAbelianSheaf U}
    (g : F₁ ⟶ F₂) :
    (smallEtalePullback v).map ((derivedShriekHigher j p n).map g) ≫
        ((exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
          ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F₂)) ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map
          ((lerayShriekBaseChange hJ wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F₂) ≫
            (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F₂))) =
      ((exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
          ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F₁)) ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map
          ((lerayShriekBaseChange hJ wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F₁) ≫
            (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F₁))) ≫
        (derivedShriekHigher j' p' n).map ((smallEtalePullback u).map g) := by
  have n1 : (smallEtalePullback v).map ((DerivedCategory.Plus.homologyFunctor _ n).map
        ((lerayShriekAb j p).map ((DerivedCategory.Plus.singleFunctor _ 0).map g))) ≫
      (exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
        ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F₂)) =
      (exactPlusHomologyNatIso (smallEtalePullback v) n).inv.app
        ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F₁)) ≫
      (DerivedCategory.Plus.homologyFunctor _ n).map ((pullPlus (smallEtalePullback v)).map
        ((lerayShriekAb j p).map ((DerivedCategory.Plus.singleFunctor _ 0).map g))) :=
    (exactPlusHomologyNatIso (smallEtalePullback v) n).inv.naturality _
  have n2 : (pullPlus (smallEtalePullback v)).map ((lerayShriekAb j p).map
        ((DerivedCategory.Plus.singleFunctor _ 0).map g)) ≫
      (lerayShriekBaseChange hJ wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F₂) =
      (lerayShriekBaseChange hJ wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F₁) ≫
      (lerayShriekAb j' p').map ((pullPlus (smallEtalePullback u)).map
        ((DerivedCategory.Plus.singleFunctor _ 0).map g)) :=
    (lerayShriekBaseChange hJ wP).naturality _
  have n3 : (pullPlus (smallEtalePullback u)).map ((DerivedCategory.Plus.singleFunctor _ 0).map g) ≫
      (exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F₂ =
      (exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F₁ ≫
      (DerivedCategory.Plus.singleFunctor _ 0).map ((smallEtalePullback u).map g) :=
    (exactPlusSingleNatIso (smallEtalePullback u) 0).hom.naturality g
  have n23 : (pullPlus (smallEtalePullback v)).map ((lerayShriekAb j p).map
        ((DerivedCategory.Plus.singleFunctor _ 0).map g)) ≫
      (lerayShriekBaseChange hJ wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F₂) ≫
        (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F₂) =
      (lerayShriekBaseChange hJ wP).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F₁) ≫
        (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback u) 0).hom.app F₁) ≫
        (lerayShriekAb j' p').map ((DerivedCategory.Plus.singleFunctor _ 0).map
          ((smallEtalePullback u).map g)) := by
    rw [← Category.assoc ((pullPlus (smallEtalePullback v)).map _), n2, Category.assoc, ← Functor.map_comp, n3,
      Functor.map_comp]
  have key := congrArg (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y') n).map n23
  simp only [Functor.map_comp] at key
  have hD : (derivedShriekHigher j p n).map g = (DerivedCategory.Plus.homologyFunctor _ n).map
      ((lerayShriekAb j p).map ((DerivedCategory.Plus.singleFunctor _ 0).map g)) := rfl
  have hD' : (derivedShriekHigher j' p' n).map ((smallEtalePullback u).map g) =
      (DerivedCategory.Plus.homologyFunctor _ n).map ((lerayShriekAb j' p').map
        ((DerivedCategory.Plus.singleFunctor _ 0).map ((smallEtalePullback u).map g))) := rfl
  rw [hD, hD', ← Category.assoc ((smallEtalePullback v).map _), n1, Category.assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [key]

private theorem eqMp_heq {α β : Sort _} (h : α = β) (a : α) : HEq (Eq.mp h a) a := by
  subst h; rfl

private theorem levels_app (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U}
    {v : Y' ⟶ Y} (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ) (ν : ℕ) :
    (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP q).app ν =
      (higherShriekBaseChange j p j' p' hJ hP q).app ((CurveTr.Dsh ℓ U).obj ν) ≫
        (RfShriek.higher j' p' q).map ((smallEtalePullbackConstantIso u).hom.app ((CurveTr.Lseq ℓ).obj ν)) := by
  simp only [higherShriekBaseChangeLevels, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

private theorem nativeLevels_decomp {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) :
    ∃ CL : CurveTr.Dsh ℓ X ⋙ derivedShriekHigher j p (((2 * (d + e) : ℕ) : ℤ)) ≅
        CurveTr.Dsh ℓ X ⋙ derivedShriekHigher i r (((2 * e : ℕ) : ℤ)) ⋙
          derivedShriekHigher k q (((2 * d : ℕ) : ℤ)),
      HEq CL (lerayConstantLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS) ∧
      ∀ ν : ℕ, (lerayNativeLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS).hom.app ν =
        (shriekHigherNatIso j p (2 * (d + e))).inv.app ((CurveTr.Dsh ℓ X).obj ν) ≫ CL.hom.app ν ≫
          (derivedShriekHigher k q (((2 * d : ℕ) : ℤ))).map
            ((shriekHigherNatIso i r (2 * e)).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
          (shriekHigherNatIso k q (2 * d)).hom.app ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν)) :=
  ⟨_, eqMp_heq _ _, fun _ => rfl⟩

private theorem combine_abstract {𝒮 𝒮' : Type*} [Category* 𝒮] [Category* 𝒮'] (V : 𝒮 ⥤ 𝒮')
    {x0 x1 x2 x3 x4 : 𝒮} {y1 y2 w0 z1 z2 u0 r0 r1 w1 w2 w3 : 𝒮'}
    (sj : x1 ≅ x0) (CL : x1 ⟶ x2) (Dg : x2 ⟶ x3) (sk : x3 ⟶ x4) (Eν : x0 ⟶ x4)
    (hEν : Eν = sj.inv ≫ CL ≫ Dg ≫ sk)
    (aK : V.obj x4 ⟶ y1) (LI : y1 ⟶ y2) (k₁ : V.obj x2 ⟶ w0) (k₂ : w0 ⟶ z1) (βkB : V.obj x3 ⟶ z2)
    (DvG : z1 ⟶ z2) (sk'B : z2 ⟶ y1) (m : z1 ⟶ u0) (t : u0 ⟶ y2)
    (aJ : V.obj x0 ⟶ r0) (hγ : r0 ⟶ r1) (Lj : V.obj x0 ⟶ r1) (hLj : Lj = aJ ≫ hγ)
    (j₁ : V.obj x1 ⟶ w1) (j₂ : w1 ⟶ w2) (sJX : w2 ⟶ r0) (Dγ : w2 ⟶ w3) (sj' : w3 ≅ r1) (CL' : w3 ⟶ u0)
    (E'ν : r1 ⟶ y2) (hE'ν : E'ν = sj'.inv ≫ CL' ≫ t)
    (hcK : V.map sk ≫ aK = βkB ≫ sk'B) (hβn : V.map Dg ≫ βkB = (k₁ ≫ k₂) ≫ DvG)
    (hK2 : DvG ≫ sk'B ≫ LI = m ≫ t) (h10 : V.map CL ≫ k₁ ≫ k₂ ≫ m = j₁ ≫ j₂ ≫ Dγ ≫ CL')
    (hcJ : V.map sj.hom ≫ aJ = (j₁ ≫ j₂) ≫ sJX) (hnJ : Dγ ≫ sj'.hom = sJX ≫ hγ) :
    V.map Eν ≫ aK ≫ LI = Lj ≫ E'ν := by
  subst hEν hLj hE'ν
  have haJ : aJ = V.map sj.inv ≫ (j₁ ≫ j₂) ≫ sJX := by
    rw [← hcJ, ← Category.assoc, ← V.map_comp, Iso.inv_hom_id, V.map_id, Category.id_comp]
  have hnJ' : sJX ≫ hγ ≫ sj'.inv = Dγ := by
    rw [← Category.assoc, ← hnJ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [V.map_comp, Category.assoc]
  rw [reassoc_of% hcK, ← Category.assoc (V.map Dg), hβn, Category.assoc, Category.assoc, hK2,
    reassoc_of% h10, haJ]
  simp only [Category.assoc]
  rw [reassoc_of% hnJ']

set_option backward.isDefEq.respectTransparency.types false in

private theorem levels_ir_derived (ℓ : ℕ) [Fact ℓ.Prime] {X M Y X' M' Y' : Scheme.{0}} {i : X ⟶ M} {r : M ⟶ Y}
    {i' : X' ⟶ M'} {r' : M' ⟶ Y'} [IsOpenImmersion i] [IsOpenImmersion i'] {vX : X' ⟶ X} {vM : M' ⟶ M}
    {vY : Y' ⟶ Y} (hI : IsPullback vX i' i vM) (hR : IsPullback vM r' r vY) (e ν : ℕ) :
    (smallEtalePullback vY).map ((shriekHigherNatIso i r (2 * e)).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
    (higherShriekBaseChangeLevels ℓ i r i' r' hI hR (2 * e)).app ν =
    (((exactPlusHomologyNatIso (smallEtalePullback vY) (((2 * e : ℕ) : ℤ))).inv.app
        ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (DerivedCategory.Plus.homologyFunctor _ (((2 * e : ℕ) : ℤ))).map
        ((lerayShriekBaseChange hI hR.w).app
            ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
          (lerayShriekAb i' r').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
            ((CurveTr.Dsh ℓ X).obj ν)))) ≫
      (derivedShriekHigher i' r' (((2 * e : ℕ) : ℤ))).map
        ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))) ≫
      (shriekHigherNatIso i' r' (2 * e)).hom.app ((CurveTr.Dsh ℓ X').obj ν) := by
  have hcI := (higherShriekBaseChange_app_eq_derived i r i' r' hI hR (2 * e) ((CurveTr.Dsh ℓ X).obj ν)).trans
    (beta_eq_assoc hI hR _ _ _)
  rw [levels_app, ← Category.assoc ((smallEtalePullback vY).map _), hcI]
  simp only [Category.assoc]
  rw [← (shriekHigherNatIso i' r' (2 * e)).hom.naturality]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem constLevels_baseChange_deg {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M X' Y' S' P' Q' M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hJ : IsPullback vX j' j vP) (hP : IsPullback vP p' p vS) (hK : IsPullback vY k' k vQ)
    (hQ : IsPullback vQ q' q vS) (hI : IsPullback vX i' i vM) (hR : IsPullback vM r' r vY)
    (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (he' : ∀ y : Y', topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hY' : IsUnit (ℓ : Γ(Y', ⊤)))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hS' : IsUnit (ℓ : Γ(S', ⊤)))
    (ν : ℕ) :
    ∀ (N Mm Dd : ℤ), 2 * ((d : ℤ) + (e : ℤ)) = N → 2 * (e : ℤ) = Mm → 2 * (d : ℤ) = Dd →
    ∀ (c₁ : CurveTr.Dsh ℓ X ⋙ derivedShriekHigher j p N ≅
        CurveTr.Dsh ℓ X ⋙ derivedShriekHigher i r Mm ⋙ derivedShriekHigher k q Dd),
    HEq c₁ (lerayConstantLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS) →
    ∀ (c₁' : CurveTr.Dsh ℓ X' ⋙ derivedShriekHigher j' p' N ≅
        CurveTr.Dsh ℓ X' ⋙ derivedShriekHigher i' r' Mm ⋙ derivedShriekHigher k' q' Dd),
    HEq c₁' (lerayConstantLevelsNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' he' hY' hS') →
    (smallEtalePullback vS).map (c₁.hom.app ν) ≫
        (exactPlusHomologyNatIso (smallEtalePullback vS) Dd).inv.app
          ((lerayShriekAb k q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
            ((derivedShriekHigher i r Mm).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (DerivedCategory.Plus.homologyFunctor _ Dd).map
          ((lerayShriekBaseChange hK hQ.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj
              ((derivedShriekHigher i r Mm).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (lerayShriekAb k' q').map ((exactPlusSingleNatIso (smallEtalePullback vY) 0).hom.app
              ((derivedShriekHigher i r Mm).obj ((CurveTr.Dsh ℓ X).obj ν)))) ≫
        (derivedShriekHigher k' q' Dd).map
          (((exactPlusHomologyNatIso (smallEtalePullback vY) Mm).inv.app
              ((lerayShriekAb i r).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
            (DerivedCategory.Plus.homologyFunctor _ Mm).map
              ((lerayShriekBaseChange hI hR.w).app
                  ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
                (lerayShriekAb i' r').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
                  ((CurveTr.Dsh ℓ X).obj ν)))) ≫
            (derivedShriekHigher i' r' Mm).map
              ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))) =
      (exactPlusHomologyNatIso (smallEtalePullback vS) N).inv.app
          ((lerayShriekAb j p).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (DerivedCategory.Plus.homologyFunctor _ N).map
          ((lerayShriekBaseChange hJ hP.w).app
              ((DerivedCategory.Plus.singleFunctor _ 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
            (lerayShriekAb j' p').map ((exactPlusSingleNatIso (smallEtalePullback vX) 0).hom.app
              ((CurveTr.Dsh ℓ X).obj ν))) ≫
        (derivedShriekHigher j' p' N).map
          ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν)) ≫
        c₁'.hom.app ν := by
  intro N Mm Dd hN hM hD c₁ hc₁ c₁' hc₁'
  subst hN hM hD
  obtain rfl := eq_of_heq hc₁
  obtain rfl := eq_of_heq hc₁'
  exact lerayConstantLevelsNatIso_baseChange w w' hp hq hr h hp' hq' hr' h' hJ hK hI hP.w hQ.w hR.w d e ℓ
    hd hd' he he' hY hY' hS hS' _ rfl _ rfl ν

set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray corner commutes with base change -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M X' Y' S' P' Q' M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [IsLocallyNoetherian Y] [IsLocallyNoetherian Y']
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hJ : IsPullback vX j' j vP) (hP : IsPullback vP p' p vS) (hK : IsPullback vY k' k vQ)
    (hQ : IsPullback vQ q' q vS) (hI : IsPullback vX i' i vM) (hR : IsPullback vM r' r vY)
    (d e ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (he' : ∀ y : Y', topologicalKrullDim ↥((i' ≫ r').base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hY' : IsUnit (ℓ : Γ(Y', ⊤)))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hS' : IsUnit (ℓ : Γ(S', ⊤)))
    (E : CurveTr.Dsh ℓ X ⋙ RfShriek.higher j p (2 * (d + e)) ≅
      CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e) ⋙ RfShriek.higher k q (2 * d))
    (hE : E = lerayNativeLevelsNatIso w j p k q i r hp hq hr h d e ℓ hd he hY hS)
    (E' : CurveTr.Dsh ℓ X' ⋙ RfShriek.higher j' p' (2 * (d + e)) ≅
      CurveTr.Dsh ℓ X' ⋙ RfShriek.higher i' r' (2 * e) ⋙ RfShriek.higher k' q' (2 * d))
    (hE' : E' = lerayNativeLevelsNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' he' hY' hS')
    (ν : ℕ) :
    (smallEtalePullback vS).map (E.hom.app ν) ≫
        (higherShriekBaseChange k q k' q' hK hQ (2 * d)).app
          ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
        (RfShriek.higher k' q' (2 * d)).map ((higherShriekBaseChangeLevels ℓ i r i' r' hI hR (2 * e)).app ν) =
      (higherShriekBaseChangeLevels ℓ j p j' p' hJ hP (2 * (d + e))).app ν ≫ E'.hom.app ν := by
  subst hE hE'
  obtain ⟨CL, hCL, hEν⟩ := nativeLevels_decomp w j p k q i r hp hq hr h d e ℓ hd he hY hS
  obtain ⟨CL', hCL', hE'ν⟩ := nativeLevels_decomp w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' he' hY' hS'

  have hsum : 2 * ((d : ℤ) + (e : ℤ)) = (((2 * (d + e) : ℕ) : ℤ)) := by push_cast; ring
  have he₀ : 2 * (e : ℤ) = (((2 * e : ℕ) : ℤ)) := by push_cast; rfl
  have hd₀ : 2 * (d : ℤ) = (((2 * d : ℕ) : ℤ)) := by push_cast; rfl
  have h10 := constLevels_baseChange_deg w w' hp hq hr h hp' hq' hr' h' hJ hP hK hQ hI hR d e ℓ hd hd' he he'
    hY hY' hS hS' ν _ _ _ hsum he₀ hd₀ CL hCL CL' hCL'

  have hcK := (higherShriekBaseChange_app_eq_derived k q k' q' hK hQ (2 * d)
    ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν))).trans
    (beta_eq_assoc hK hQ _ _ _)
  have hcJ := (higherShriekBaseChange_app_eq_derived j p j' p' hJ hP (2 * (d + e)) ((CurveTr.Dsh ℓ X).obj ν)).trans
    (beta_eq_assoc hJ hP _ _ _)

  have hβn := beta_naturality hK hQ.w (((2 * d : ℕ) : ℤ))
    ((shriekHigherNatIso i r (2 * e)).hom.app ((CurveTr.Dsh ℓ X).obj ν))

  have hI2 := levels_ir_derived ℓ hI hR e ν
  have hn₁ : (derivedShriekHigher k' q' (((2 * d : ℕ) : ℤ))).map
        ((higherShriekBaseChangeLevels ℓ i r i' r' hI hR (2 * e)).app ν) ≫
      (shriekHigherNatIso k' q' (2 * d)).hom.app
        ((RfShriek.higher i' r' (2 * e)).obj ((CurveTr.Dsh ℓ X').obj ν)) =
      (shriekHigherNatIso k' q' (2 * d)).hom.app
        ((smallEtalePullback vY).obj ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν))) ≫
      (RfShriek.higher k' q' (2 * d)).map ((higherShriekBaseChangeLevels ℓ i r i' r' hI hR (2 * e)).app ν) :=
    (shriekHigherNatIso k' q' (2 * d)).hom.naturality _
  have hnJ := (shriekHigherNatIso j' p' (2 * (d + e))).hom.naturality
    ((smallEtalePullbackConstantIso vX).hom.app ((CurveTr.Lseq ℓ).obj ν))
  refine combine_abstract (smallEtalePullback vS) ((shriekHigherNatIso j p (2 * (d + e))).app _) (CL.hom.app ν)
    _ _ _ (hEν ν) _ _ _ _ _ _ _ _ _ _ _ _ (levels_app ℓ j p j' p' hJ hP (2 * (d + e)) ν)
    _ _ _ _ ((shriekHigherNatIso j' p' (2 * (d + e))).app _) _ _ (hE'ν ν) hcK hβn ?_ h10 hcJ hnJ
  rw [← hn₁, ← Functor.map_comp_assoc, hI2]
  simp only [Functor.map_comp, Category.assoc]

end WeilConjectures.Etale
end

end
