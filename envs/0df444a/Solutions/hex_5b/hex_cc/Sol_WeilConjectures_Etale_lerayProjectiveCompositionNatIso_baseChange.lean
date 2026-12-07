-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:38:53.814782+00:00
-- url     : https://prove2.me/submissions/6d3345b2-6ba1-4594-b801-e25764f8a507

import Mathlib
import Theorems.hex_4f.hex_e0.Thm_WeilConjectures_Etale_lerayCompactificationGraph_baseChange
import Theorems.hex_5a.hex_64.Thm_WeilConjectures_Etale_lerayDominatedNatIso_baseChange
import Theorems.hex_ee.hex_d6.Thm_WeilConjectures_Etale_lerayIndependentNatIso_baseChange
import Theorems.hex_b6.hex_c3.Thm_WeilConjectures_Etale_lerayThroughOpenNatIso_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso lerayCompactificationGraph lerayProjectiveCompositionNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
open private WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr from Definitions.hex_1c.hex_da.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private theorem comp_baseChange_abstract {D C₀ C₀' M M' C C' : Type*} [Category* D] [Category* C₀]
    [Category* C₀'] [Category* M] [Category* M'] [Category* C] [Category* C']
    (E : D ⥤ C₀) (vXf : C₀ ⥤ C₀') (vYf : M ⥤ M') (V : C ⥤ C') (A : M ⥤ C) (A' : M' ⥤ C')
    {Aj Au Avt : C₀ ⥤ C} {Avs Air : C₀ ⥤ M} {Aj' Au' Avt' : C₀' ⥤ C'} {Avs' Air' : C₀' ⥤ M'}
    (c : E ⋙ Aj ≅ E ⋙ Air ⋙ A) (c' : (E ⋙ vXf) ⋙ Aj' ≅ (E ⋙ vXf) ⋙ Air' ⋙ A')
    (e₁ : E ⋙ Au ≅ E ⋙ Aj) (tr : E ⋙ Au ≅ E ⋙ Avt) (e₂ : E ⋙ Avt ≅ E ⋙ Avs ⋙ A)
    (e₃ : E ⋙ Avs ≅ E ⋙ Air)
    (e₁' : (E ⋙ vXf) ⋙ Au' ≅ (E ⋙ vXf) ⋙ Aj') (tr' : (E ⋙ vXf) ⋙ Au' ≅ (E ⋙ vXf) ⋙ Avt')
    (e₂' : (E ⋙ vXf) ⋙ Avt' ≅ (E ⋙ vXf) ⋙ Avs' ⋙ A') (e₃' : (E ⋙ vXf) ⋙ Avs' ≅ (E ⋙ vXf) ⋙ Air')
    (hc : c = e₁.symm ≪≫ tr ≪≫ e₂ ≪≫ (Functor.associator E Avs A).symm ≪≫
      Functor.isoWhiskerRight e₃ A ≪≫ Functor.associator E Air A)
    (hc' : c' = e₁'.symm ≪≫ tr' ≪≫ e₂' ≪≫ (Functor.associator (E ⋙ vXf) Avs' A').symm ≪≫
      Functor.isoWhiskerRight e₃' A' ≪≫ Functor.associator (E ⋙ vXf) Air' A')
    (βj : Aj ⋙ V ⟶ vXf ⋙ Aj') (βu : Au ⋙ V ⟶ vXf ⋙ Au') (βvt : Avt ⋙ V ⟶ vXf ⋙ Avt')
    (βk : A ⋙ V ⟶ vYf ⋙ A') (βvs : Avs ⋙ vYf ⟶ vXf ⋙ Avs') (βir : Air ⋙ vYf ⟶ vXf ⋙ Air') (x : D)
    (g1 : V.map (e₁.hom.app x) ≫ βj.app (E.obj x) = βu.app (E.obj x) ≫ e₁'.hom.app x)
    (gt : V.map (tr.hom.app x) ≫ βvt.app (E.obj x) = βu.app (E.obj x) ≫ tr'.hom.app x)
    (g2 : V.map (e₂.hom.app x) ≫ βk.app (Avs.obj (E.obj x)) ≫ A'.map (βvs.app (E.obj x)) =
      βvt.app (E.obj x) ≫ e₂'.hom.app x)
    (g3 : vYf.map (e₃.hom.app x) ≫ βir.app (E.obj x) = βvs.app (E.obj x) ≫ e₃'.hom.app x) :
    V.map (c.hom.app x) ≫ βk.app (Air.obj (E.obj x)) ≫ A'.map (βir.app (E.obj x)) =
      βj.app (E.obj x) ≫ c'.hom.app x := by
  subst hc hc'
  have hinv : V.map (e₁.inv.app x) ≫ βu.app (E.obj x) = βj.app (E.obj x) ≫ e₁'.inv.app x := by
    calc V.map (e₁.inv.app x) ≫ βu.app (E.obj x)
        = V.map (e₁.inv.app x) ≫ βu.app (E.obj x) ≫ e₁'.hom.app x ≫ e₁'.inv.app x := by
          rw [Iso.hom_inv_id_app]; exact congrArg _ (Category.comp_id (βu.app (E.obj x))).symm
      _ = V.map (e₁.inv.app x) ≫ V.map (e₁.hom.app x) ≫ βj.app (E.obj x) ≫ e₁'.inv.app x := by
          rw [← reassoc_of% g1]
      _ = βj.app (E.obj x) ≫ e₁'.inv.app x := by
          rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
            Category.id_comp]
  have nat := βk.naturality (e₃.hom.app x)
  simp only [Functor.comp_map] at nat
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  rw [reassoc_of% nat, ← Functor.map_comp, g3, Functor.map_comp, reassoc_of% g2, reassoc_of% gt,
    reassoc_of% hinv]

private theorem comp_baseChange_abstract_eq {D C₀ C₀' M M' C C' : Type*} [Category* D] [Category* C₀]
    [Category* C₀'] [Category* M] [Category* M'] [Category* C] [Category* C']
    (E : D ⥤ C₀) (vXf : C₀ ⥤ C₀') (vYf : M ⥤ M') (V : C ⥤ C') (A : M ⥤ C) (A' : M' ⥤ C')
    {Aj Au Avt : C₀ ⥤ C} {Avs Air : C₀ ⥤ M} {Aj' Au' Avt' : C₀' ⥤ C'} {Avs' Air' : C₀' ⥤ M'}
    (c : E ⋙ Aj ≅ E ⋙ Air ⋙ A) (c' : (E ⋙ vXf) ⋙ Aj' ≅ (E ⋙ vXf) ⋙ Air' ⋙ A')
    (e₁ : E ⋙ Au ≅ E ⋙ Aj) (e : E ⋙ Avt = E ⋙ Au) (e₂ : E ⋙ Avt ≅ E ⋙ Avs ⋙ A)
    (e₃ : E ⋙ Avs ≅ E ⋙ Air)
    (e₁' : (E ⋙ vXf) ⋙ Au' ≅ (E ⋙ vXf) ⋙ Aj') (e' : (E ⋙ vXf) ⋙ Avt' = (E ⋙ vXf) ⋙ Au')
    (e₂' : (E ⋙ vXf) ⋙ Avt' ≅ (E ⋙ vXf) ⋙ Avs' ⋙ A') (e₃' : (E ⋙ vXf) ⋙ Avs' ≅ (E ⋙ vXf) ⋙ Air')
    (hc : c = e₁.symm ≪≫ (eqToIso e).symm ≪≫ e₂ ≪≫ (Functor.associator E Avs A).symm ≪≫
      Functor.isoWhiskerRight e₃ A ≪≫ Functor.associator E Air A)
    (hc' : c' = e₁'.symm ≪≫ (eqToIso e').symm ≪≫ e₂' ≪≫ (Functor.associator (E ⋙ vXf) Avs' A').symm ≪≫
      Functor.isoWhiskerRight e₃' A' ≪≫ Functor.associator (E ⋙ vXf) Air' A')
    (βj : Aj ⋙ V ⟶ vXf ⋙ Aj') (βu : Au ⋙ V ⟶ vXf ⋙ Au') (βvt : Avt ⋙ V ⟶ vXf ⋙ Avt')
    (βk : A ⋙ V ⟶ vYf ⋙ A') (βvs : Avs ⋙ vYf ⟶ vXf ⋙ Avs') (βir : Air ⋙ vYf ⟶ vXf ⋙ Air') (x : D)
    (hA : Avt = Au) (hA' : Avt' = Au') (hβ : HEq βvt βu)
    (g1 : V.map (e₁.hom.app x) ≫ βj.app (E.obj x) = βu.app (E.obj x) ≫ e₁'.hom.app x)
    (g2 : V.map (e₂.hom.app x) ≫ βk.app (Avs.obj (E.obj x)) ≫ A'.map (βvs.app (E.obj x)) =
      βvt.app (E.obj x) ≫ e₂'.hom.app x)
    (g3 : vYf.map (e₃.hom.app x) ≫ βir.app (E.obj x) = βvs.app (E.obj x) ≫ e₃'.hom.app x) :
    V.map (c.hom.app x) ≫ βk.app (Air.obj (E.obj x)) ≫ A'.map (βir.app (E.obj x)) =
      βj.app (E.obj x) ≫ c'.hom.app x := by
  have gt : V.map ((eqToIso e).symm.hom.app x) ≫ βvt.app (E.obj x) =
      βu.app (E.obj x) ≫ (eqToIso e').symm.hom.app x := by
    subst hA hA'
    obtain rfl := eq_of_heq hβ
    simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_hom, NatTrans.id_app]
    rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact comp_baseChange_abstract E vXf vYf V A A' c c' e₁ (eqToIso e).symm e₂ e₃ e₁' (eqToIso e').symm e₂' e₃'
    hc hc' βj βu βvt βk βvs βir x g1 gt g2 g3

private theorem lerayShriekAb_eq {X T S : Scheme.{0}} {u₁ u₂ : X ⟶ T} [IsOpenImmersion u₁] [IsOpenImmersion u₂]
    {f₁ f₂ : T ⟶ S} (hu : u₁ = u₂) (hf : f₁ = f₂) : lerayShriekAb u₁ f₁ = lerayShriekAb u₂ f₂ := by
  subst hu hf
  rfl

private theorem lerayShriekBaseChange_heq {X S X' S' T T' : Scheme.{0}} {vX : X' ⟶ X} {v : S' ⟶ S} {vT : T' ⟶ T}
    {u₁ u₂ : X ⟶ T} [IsOpenImmersion u₁] [IsOpenImmersion u₂] {f₁ f₂ : T ⟶ S}
    {u₁' u₂' : X' ⟶ T'} [IsOpenImmersion u₁'] [IsOpenImmersion u₂'] {f₁' f₂' : T' ⟶ S'}
    (hu : u₁ = u₂) (hf : f₁ = f₂) (hu' : u₁' = u₂') (hf' : f₁' = f₂')
    (H₁ : IsPullback vX u₁' u₁ vT) (H₂ : IsPullback vX u₂' u₂ vT)
    (w₁ : vT ≫ f₁ = f₁' ≫ v) (w₂ : vT ≫ f₂ = f₂' ≫ v) :
    HEq (lerayShriekBaseChange H₁ w₁) (lerayShriekBaseChange H₂ w₂) := by
  subst hu hf hu' hf'
  exact HEq.rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem comp_baseChange_models {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M T X' Y' S' P' Q' M' T' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (hr : LocallyProjective K r) (hr' : LocallyProjective K r')
    {u : X ⟶ T} [IsOpenImmersion u] {a : T ⟶ P} [IsProper a] {b : T ⟶ Q} [IsProper b]
    (ha : LocallyProjective K a) (hb : LocallyProjective K b) (Ha : IsPullback u (𝟙 X) a j)
    (hab : a ≫ p = b ≫ q)
    {u' : X' ⟶ T'} [IsOpenImmersion u'] {a' : T' ⟶ P'} [IsProper a'] {b' : T' ⟶ Q'} [IsProper b']
    (ha' : LocallyProjective K a') (hb' : LocallyProjective K b') (Ha' : IsPullback u' (𝟙 X') a' j')
    (hab' : a' ≫ p' = b' ≫ q')
    {v : X ⟶ pullback b k} [IsOpenImmersion v] (h₁ : v ≫ pullback.fst b k = u)
    (h₂ : v ≫ pullback.snd b k = i ≫ r) [IsProper (pullback.snd b k)]
    (hs : LocallyProjective K (pullback.snd b k))
    [LocallyOfFiniteType (pullback.snd b k ≫ (k ≫ (q ≫ w)))] [LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w)))]
    {v' : X' ⟶ pullback b' k'} [IsOpenImmersion v'] (h₁' : v' ≫ pullback.fst b' k' = u')
    (h₂' : v' ≫ pullback.snd b' k' = i' ≫ r') [IsProper (pullback.snd b' k')]
    (hs' : LocallyProjective K (pullback.snd b' k'))
    [LocallyOfFiniteType (pullback.snd b' k' ≫ (k' ≫ (q' ≫ w')))]
    [LocallyOfFiniteType (r' ≫ (k' ≫ (q' ≫ w')))]
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S} {vT : T' ⟶ T}
    {vT₂ : pullback b' k' ⟶ pullback b k}
    (hj : IsPullback vX j' j vP) (hk : IsPullback vY k' k vQ) (hi : IsPullback vX i' i vM)
    (wP : vP ≫ p = p' ≫ vS) (wQ : vQ ≫ q = q' ≫ vS) (wR : vM ≫ r = r' ≫ vY)
    (hu : IsPullback vX u' u vT) (hva : vT ≫ a = a' ≫ vP) (hvb : vT ≫ b = b' ≫ vQ)
    (hv : IsPullback vX v' v vT₂) (htP : IsPullback vT₂ (pullback.fst b' k') (pullback.fst b k) vT)
    (ws : vT₂ ≫ pullback.snd b k = pullback.snd b' k' ≫ vY)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))
    (hu₀ : E ⋙ lerayShriekAb (v ≫ pullback.fst b k) (b ≫ q) = E ⋙ lerayShriekAb u (a ≫ p))
    (hu₀' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb (v' ≫ pullback.fst b' k') (b' ≫ q') =
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb u' (a' ≫ p'))
    (c : E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q)
    (hc : c = (lerayDominatedNatIso j p a ha u Ha E hE).symm ≪≫ (eqToIso hu₀).symm ≪≫
      WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst b k) (pullback.snd b k) b
        hb k (IsPullback.of_hasPullback b k) v q E hE ≪≫
      (Functor.associator E (lerayShriekAb v (pullback.snd b k)) (lerayShriekAb k q)).symm ≪≫
      Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ (q ≫ w)) v (pullback.snd b k) i r hs hr h₂ E hE)
        (lerayShriekAb k q) ≪≫
      Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q))
    (c' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb j' p' ≅
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r' ⋙ lerayShriekAb k' q')
    (hc' : c' = (lerayDominatedNatIso j' p' a' ha' u' Ha' _ hE').symm ≪≫ (eqToIso hu₀').symm ≪≫
      WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst b' k') (pullback.snd b' k')
        b' hb' k' (IsPullback.of_hasPullback b' k') v' q' _ hE' ≪≫
      (Functor.associator (E ⋙ pullPlus (smallEtalePullback vX)) (lerayShriekAb v' (pullback.snd b' k'))
        (lerayShriekAb k' q')).symm ≪≫
      Functor.isoWhiskerRight (lerayIndependentNatIso (k' ≫ (q' ≫ w')) v' (pullback.snd b' k') i' r' hs' hr'
        h₂' _ hE') (lerayShriekAb k' q') ≪≫
      Functor.associator (E ⋙ pullPlus (smallEtalePullback vX)) (lerayShriekAb i' r') (lerayShriekAb k' q'))
    (x : D) :
    (pullPlus (smallEtalePullback vS)).map (c.hom.app x) ≫
        (lerayShriekBaseChange hk wQ).app ((lerayShriekAb i r).obj (E.obj x)) ≫
        (lerayShriekAb k' q').map ((lerayShriekBaseChange hi wR).app (E.obj x)) =
      (lerayShriekBaseChange hj wP).app (E.obj x) ≫ c'.hom.app x := by
  have wAP : vT ≫ (a ≫ p) = (a' ≫ p') ≫ vS := by
    rw [← Category.assoc, hva, Category.assoc, wP, Category.assoc]
  have wbq : vT ≫ (b ≫ q) = (b' ≫ q') ≫ vS := by
    rw [← Category.assoc, hvb, Category.assoc, wQ, Category.assoc]
  have g1 := lerayDominatedNatIso_baseChange (ha := ha) (ha' := ha') (H := Ha) (H' := Ha') (hj := hj)
    (hu := hu) (wA := hva) (wP := wP) (wAP := wAP) E hE hE' x
  have g2 := lerayThroughOpenNatIso_baseChange (hb := hb) (hb' := hb') (H := IsPullback.of_hasPullback b k)
    (H' := IsPullback.of_hasPullback b' k') (hv := hv) (htP := htP) (hk := hk) (wb := hvb) (ws := ws)
    (wq := wQ) (wbq := wbq) E hE hE' x
  have g3 := lerayIndependentNatIso_baseChange (w := k ≫ (q ≫ w)) (j := v) (p := pullback.snd b k) (k := i)
    (q := r) (hp := hs) (hq := hr) (h := h₂) (w' := k' ≫ (q' ≫ w')) (j' := v') (p' := pullback.snd b' k')
    (k' := i') (q' := r') (hp' := hs') (hq' := hr') (h' := h₂') (hj := hv) (hk := hi) (wP := ws) (wQ := wR)
    (E := E) (hE := hE) (hE' := hE') (I := _) (hI := rfl) (I' := _) (hI' := rfl) x
  refine comp_baseChange_abstract_eq E (pullPlus (smallEtalePullback vX)) (pullPlus (smallEtalePullback vY))
    (pullPlus (smallEtalePullback vS)) (lerayShriekAb k q) (lerayShriekAb k' q') c c'
    (lerayDominatedNatIso j p a ha u Ha E hE) hu₀
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst b k) (pullback.snd b k) b
      hb k (IsPullback.of_hasPullback b k) v q E hE)
    (lerayIndependentNatIso (k ≫ (q ≫ w)) v (pullback.snd b k) i r hs hr h₂ E hE)
    (lerayDominatedNatIso j' p' a' ha' u' Ha' _ hE') hu₀'
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst b' k') (pullback.snd b' k')
      b' hb' k' (IsPullback.of_hasPullback b' k') v' q' _ hE')
    (lerayIndependentNatIso (k' ≫ (q' ≫ w')) v' (pullback.snd b' k') i' r' hs' hr' h₂' _ hE')
    ?_ ?_
    (lerayShriekBaseChange hj wP) (lerayShriekBaseChange hu wAP) (lerayShriekBaseChange (hv.paste_vert htP) wbq)
    (lerayShriekBaseChange hk wQ) (lerayShriekBaseChange hv ws) (lerayShriekBaseChange hi wR) x
    (lerayShriekAb_eq h₁ hab.symm) (lerayShriekAb_eq h₁' hab'.symm)
    (lerayShriekBaseChange_heq h₁ hab.symm h₁' hab'.symm (hv.paste_vert htP) hu wbq wAP) ?_ ?_ ?_
  · exact hc
  · exact hc'
  · exact g1
  · exact g2
  · exact g3

private theorem exists_pullback_baseChange {X T Q Y X' T' Q' Y' : Scheme.{0}} {b : T ⟶ Q} {k : Y ⟶ Q}
    {b' : T' ⟶ Q'} {k' : Y' ⟶ Q'} {vX : X' ⟶ X} {vT : T' ⟶ T} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y}
    {u : X ⟶ T} {u' : X' ⟶ T'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {v : X ⟶ pullback b k} {v' : X' ⟶ pullback b' k'}
    (h₁ : v ≫ pullback.fst b k = u) (h₂ : v ≫ pullback.snd b k = f)
    (h₁' : v' ≫ pullback.fst b' k' = u') (h₂' : v' ≫ pullback.snd b' k' = f')
    (hvb : vT ≫ b = b' ≫ vQ) (hk : IsPullback vY k' k vQ) (hu : IsPullback vX u' u vT)
    (hf : vX ≫ f = f' ≫ vY) :
    ∃ vT₂ : pullback b' k' ⟶ pullback b k,
      IsPullback vX v' v vT₂ ∧ IsPullback vT₂ (pullback.fst b' k') (pullback.fst b k) vT ∧
        vT₂ ≫ pullback.snd b k = pullback.snd b' k' ≫ vY := by
  have hcond : (pullback.fst b' k' ≫ vT) ≫ b = (pullback.snd b' k' ≫ vY) ≫ k := by
    rw [Category.assoc, hvb, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc, hk.w]
  have hfst : pullback.lift (pullback.fst b' k' ≫ vT) (pullback.snd b' k' ≫ vY) hcond ≫ pullback.fst b k =
      pullback.fst b' k' ≫ vT := pullback.lift_fst _ _ _
  have hsnd : pullback.lift (pullback.fst b' k' ≫ vT) (pullback.snd b' k' ≫ vY) hcond ≫ pullback.snd b k =
      pullback.snd b' k' ≫ vY := pullback.lift_snd _ _ _
  have big : IsPullback (pullback.snd b' k' ≫ vY) (pullback.fst b' k') k (b' ≫ vQ) :=
    (IsPullback.of_hasPullback b' k').flip.paste_horiz hk
  have htP : IsPullback (pullback.lift (pullback.fst b' k' ≫ vT) (pullback.snd b' k' ≫ vY) hcond)
      (pullback.fst b' k') (pullback.fst b k) vT := by
    refine IsPullback.of_right ?_ hfst (IsPullback.of_hasPullback b k).flip
    rw [hsnd, hvb]
    exact big
  have hcomm : vX ≫ v = v' ≫ pullback.lift (pullback.fst b' k' ≫ vT) (pullback.snd b' k' ≫ vY) hcond := by
    apply pullback.hom_ext
    · rw [Category.assoc, h₁, Category.assoc, hfst, ← Category.assoc, h₁', hu.w]
    · rw [Category.assoc, h₂, Category.assoc, hsnd, ← Category.assoc, h₂', hf]
  refine ⟨_, ?_, htP, hsnd⟩
  refine IsPullback.of_bot ?_ hcomm htP
  rw [h₁, h₁']
  exact hu

set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray composition isomorphism commutes with base change -/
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
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hj : IsPullback vX j' j vP) (hk : IsPullback vY k' k vQ) (hi : IsPullback vX i' i vM)
    (wP : vP ≫ p = p' ≫ vS) (wQ : vQ ≫ q = q' ≫ vS) (wR : vM ≫ r = r' ≫ vY)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))
    (c : E ⋙ lerayShriekAb j p ≅ E ⋙ lerayShriekAb i r ⋙ lerayShriekAb k q)
    (hc : c = lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE)
    (c' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb j' p' ≅
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r' ⋙ lerayShriekAb k' q')
    (hc' : c' = lerayProjectiveCompositionNatIso w' j' p' k' q' i' r' hp' hq' hr' h'
      (E ⋙ pullPlus (smallEtalePullback vX)) hE') (x : D) :
    (pullPlus (smallEtalePullback vS)).map (c.hom.app x) ≫
        (lerayShriekBaseChange hk wQ).app ((lerayShriekAb i r).obj (E.obj x)) ≫
        (lerayShriekAb k' q').map ((lerayShriekBaseChange hi wR).app (E.obj x)) =
      (lerayShriekBaseChange hj wP).app (E.obj x) ≫ c'.hom.app x := by

  have hf : vX ≫ (i ≫ r) = (i' ≫ r') ≫ vY := by
    simp only [Category.assoc]
    rw [reassoc_of% hi.w, wR]
  have hfk : vX ≫ ((i ≫ r) ≫ k) = ((i' ≫ r') ≫ k') ≫ vQ := by
    simp only [Category.assoc]
    rw [reassoc_of% hi.w, reassoc_of% wR, hk.w]
  obtain ⟨vT, hva, hvb, hu⟩ := lerayCompactificationGraph_baseChange w j p k q (i ≫ r) hp hq h
    w' j' p' k' q' (i' ≫ r') hp' hq' h' hj hfk wP wQ

  let G := lerayCompactificationGraph w j p k q (i ≫ r) hp hq h
  let G' := lerayCompactificationGraph w' j' p' k' q' (i' ≫ r') hp' hq' h'
  haveI : IsOpenImmersion G.exists_open_model.choose := G.exists_open_model.choose_spec.1
  haveI : IsOpenImmersion G'.exists_open_model.choose := G'.exists_open_model.choose_spec.1
  have h₁ : G.exists_open_model.choose ≫ pullback.fst G.b k = G.u := G.exists_open_model.choose_spec.2.1
  have h₂ : G.exists_open_model.choose ≫ pullback.snd G.b k = i ≫ r := G.exists_open_model.choose_spec.2.2
  have h₁' : G'.exists_open_model.choose ≫ pullback.fst G'.b k' = G'.u :=
    G'.exists_open_model.choose_spec.2.1
  have h₂' : G'.exists_open_model.choose ≫ pullback.snd G'.b k' = i' ≫ r' :=
    G'.exists_open_model.choose_spec.2.2
  obtain ⟨vT₂, hv, htP, ws⟩ := exists_pullback_baseChange h₁ h₂ h₁' h₂' hvb hk hu hf

  haveI : LocallyOfFiniteType (k ≫ (q ≫ w)) := inferInstance
  haveI : LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w))) := inferInstance
  haveI : IsProper (pullback.snd G.b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have hs : LocallyProjective K (pullback.snd G.b k) := by
    have e := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed (pullbackSymmetry G.b k).hom
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst k G.b (q ≫ w) G.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  haveI : LocallyOfFiniteType (pullback.snd G.b k ≫ (k ≫ (q ≫ w))) := inferInstance
  haveI : LocallyOfFiniteType (k' ≫ (q' ≫ w')) := inferInstance
  haveI : LocallyOfFiniteType (r' ≫ (k' ≫ (q' ≫ w'))) := inferInstance
  haveI : IsProper (pullback.snd G'.b k') := MorphismProperty.pullback_snd _ _ inferInstance
  have hs' : LocallyProjective K (pullback.snd G'.b k') := by
    have e := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed (pullbackSymmetry G'.b k').hom
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst k' G'.b (q' ≫ w') G'.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  haveI : LocallyOfFiniteType (pullback.snd G'.b k' ≫ (k' ≫ (q' ≫ w'))) := inferInstance
  have hu₀ : E ⋙ lerayShriekAb (G.exists_open_model.choose ≫ pullback.fst G.b k) (G.b ≫ q) =
      E ⋙ lerayShriekAb G.u (G.a ≫ p) := by
    rw [WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr h₁, G.overBase]
  have hu₀' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙
        lerayShriekAb (G'.exists_open_model.choose ≫ pullback.fst G'.b k') (G'.b ≫ q') =
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb G'.u (G'.a ≫ p') := by
    rw [WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr h₁', G'.overBase]
  exact comp_baseChange_models w w' hr hr' G.leftProjective G.rightProjective G.leftSquare G.overBase
    G'.leftProjective G'.rightProjective G'.leftSquare G'.overBase h₁ h₂ hs h₁' h₂' hs' hj hk hi wP wQ wR
    hu hva hvb hv htP ws E hE hE' hu₀ hu₀' c (hc.trans rfl) c' (hc'.trans rfl) x

end WeilConjectures.Etale
end

end
