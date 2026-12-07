-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:12.429371+00:00
-- url     : https://prove2.me/submissions/76d12b81-e630-48f2-a221-10d7db25ab90

import Mathlib
import Definitions.hex_4b.hex_df.Def_WeilConjectures_Etale_LerayDominatedNatIsoBaseChangeDefs
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
import Theorems.hex_cd.hex_4c.Thm_WeilConjectures_Etale_OpenProperExchange_openProperExchange_eq_lerayOpenExchange
import Theorems.hex_1c.hex_51.Thm_WeilConjectures_Etale_derivedBaseChange_id
import Theorems.hex_95.hex_e1.Thm_WeilConjectures_Etale_derivedBaseChange_vcomp_app
import Theorems.hex_80.hex_b2.Thm_WeilConjectures_Etale_openProperExchange_baseChange
import Theorems.hex_23.hex_15.Thm_WeilConjectures_Etale_shriekBaseChangePlus_id

attribute [local instance] WeilConjectures.Etale.o3bc5gShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_baseChange`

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

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.o3bc5gDefShriekLimits

set_option backward.isDefEq.respectTransparency.types false in
theorem shriekPushId_eq (X : Scheme.{0}) :
    WeilConjectures.PoincareDuality.TraceFK.shriekPushId X =
      Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
        pushIdPlus X :=
  rfl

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {k : Type} [Field k] [PerfectField k] {X P S T : Scheme.{0}}
  {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} {a : T ⟶ P} [IsProper a] {u : X ⟶ T} [IsOpenImmersion u]

set_option backward.isDefEq.respectTransparency.types false in
private theorem dom_hom_app (ha : LocallyProjective k a) (H : IsPullback u (𝟙 X) a j) {D : Type*}
    [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (x : D) :
    (lerayDominatedNatIso j p a ha u H E hE).hom.app x =
      (derivedPushCompositionNatIso a p).hom.app ((pullPlus (shriek u)).obj (E.obj x)) ≫
        (derivedPush p).map ((eqToHom (show E ⋙ lerayShriekAb u a = E ⋙ lerayShriekAb (𝟙 X ≫ u) a by
            simp only [Category.id_comp])).app x ≫
          (lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).inv.app x ≫
          (pullPlus (shriek j)).map
            ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app (E.obj x))) := by
  simp [lerayDominatedNatIso]
  repeat erw [Category.id_comp]
  rfl

variable {X' P' S' T' : Scheme.{0}} {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} {a' : T' ⟶ P'}
  [IsProper a'] {u' : X' ⟶ T'} [IsOpenImmersion u'] {vX : X' ⟶ X} {vP : P' ⟶ P} {vT : T' ⟶ T}
  {v : S' ⟶ S}

private lemma chain2 {𝒞 : Type*} [Category* 𝒞] {a b c d e : 𝒞} {θX : a ⟶ b} {g : b ⟶ d}
    {i1 : d ⟶ d} {π : d ⟶ e} {Lf : a ⟶ c} {i2 : c ⟶ c} {θY : c ⟶ d} {Lπ : c ⟶ e}
    (nθ : Lf ≫ θY = θX ≫ g) (gb : θY ≫ π = Lπ) (h1 : i1 = 𝟙 _) (h2 : i2 = 𝟙 _) :
    θX ≫ g ≫ i1 ≫ π = Lf ≫ i2 ≫ Lπ := by
  subst h1 h2
  rw [Category.id_comp, Category.id_comp, ← reassoc_of% nθ, gb]

set_option backward.isDefEq.respectTransparency.types false in

private theorem pushId_baseChange (vX : X' ⟶ X) (wR : vX ≫ 𝟙 X = 𝟙 X' ≫ vX)
    (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (derivedBaseChange wR).app ((pullPlus (shriek (𝟙 X))).obj M) ≫
        (derivedPush (𝟙 X')).map ((shriekBaseChangePlus (IsPullback.id_vert vX)).hom.app M) ≫
        (WeilConjectures.PoincareDuality.TraceFK.shriekPushId X').hom.app ((pullPlus (smallEtalePullback vX)).obj M) =
      (pullPlus (smallEtalePullback vX)).map
        ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app M) := by
  rw [shriekPushId_eq, shriekPushId_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Functor.map_comp]
  have ga := shriekBaseChangePlus_id vX (IsPullback.id_vert vX) M
  have gb := derivedBaseChange_id vX wR M
  have nθ := (derivedBaseChange wR).naturality ((shriekIdPlus X).hom.app M)
  simp only [Functor.comp_map] at nθ
  rw [← Functor.map_comp_assoc, ga]
  exact chain2 nθ gb rfl (CategoryTheory.Functor.map_id _ _)

set_option backward.isDefEq.respectTransparency.types false in
private theorem openProperExchange_app_id {U P₀ X₀ V Y : Scheme.{0}} (jP : P₀ ⟶ X₀) [IsOpenImmersion jP]
    (r : P₀ ⟶ V) (g : X₀ ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P₀) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (x : D) :
    (OpenProperExchange.openProperExchange jP r g jV H j E).app x =
      (OpenProperExchange.openProperExchange jP r g jV H j (𝟭 _)).app (E.obj x) := by
  simp [OpenProperExchange.openProperExchange, OpenProperExchange.adjunctionExchange]

set_option backward.isDefEq.respectTransparency.types false in

private theorem core (ha : LocallyProjective k a) (ha' : LocallyProjective k a')
    (H : IsPullback u (𝟙 X) a j) (H' : IsPullback u' (𝟙 X') a' j') (hj : IsPullback vX j' j vP)
    (hu : IsPullback vX u' u vT) (wA : vT ≫ a = a' ≫ vP) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX))) (x : D) :
    (pullPlus (smallEtalePullback vP)).map
        ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).inv.app x ≫
          (pullPlus (shriek j)).map
            ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app (E.obj x))) ≫
        (shriekBaseChangePlus hj).hom.app (E.obj x) =
      (derivedBaseChange wA).app ((pullPlus (shriek u)).obj (E.obj x)) ≫
        (derivedPush a').map ((shriekBaseChangePlus hu).hom.app (E.obj x)) ≫
        (lerayOpenExchangeNatIso u' (𝟙 X') a' ha' j' H' (𝟙 X') (E ⋙ pullPlus (smallEtalePullback vX))
          hE').inv.app x ≫
        (pullPlus (shriek j')).map ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X').hom.app
          ((pullPlus (smallEtalePullback vX)).obj (E.obj x))) := by
  have wR : vX ≫ 𝟙 X = 𝟙 X' ≫ vX := by simp
  have fx := openProperExchange_baseChange H H' (IsPullback.id_vert vX) hu hj wA wR (E.obj x)
  have sq := congr_app (OpenProperExchange.openProperExchange_eq_lerayOpenExchange u (𝟙 X) a ha j H
    (𝟙 X) E hE) x
  have sq' := congr_app (OpenProperExchange.openProperExchange_eq_lerayOpenExchange u' (𝟙 X') a' ha' j'
    H' (𝟙 X') (E ⋙ pullPlus (smallEtalePullback vX)) hE') x
  have nσ := (shriekBaseChangePlus hj).hom.naturality
    ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app (E.obj x))
  simp only [Functor.comp_map] at nσ
  have I := congrArg (fun m ↦ (pullPlus (shriek j')).map m) (pushId_baseChange vX wR (E.obj x))
  simp only [Functor.map_comp] at I fx
  rw [openProperExchange_app_id] at sq sq'
  rw [sq] at fx
  erw [sq'] at fx
  have fx' : (shriekBaseChangePlus hj).hom.app ((lerayShriekAb (𝟙 X) (𝟙 X)).obj (E.obj x)) ≫
      (pullPlus (shriek j')).map ((derivedBaseChange wR).app ((pullPlus (shriek (𝟙 X))).obj (E.obj x))) ≫
      (pullPlus (shriek j')).map ((derivedPush (𝟙 X')).map
        ((shriekBaseChangePlus (IsPullback.id_vert vX)).hom.app (E.obj x))) =
      (pullPlus (smallEtalePullback vP)).map
        ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).hom.app x) ≫
      (derivedBaseChange wA).app ((pullPlus (shriek (𝟙 X ≫ u))).obj (E.obj x)) ≫
      (derivedPush a').map ((shriekBaseChangePlus ((IsPullback.id_vert vX).paste_vert hu)).hom.app
        (E.obj x)) ≫
      (lerayOpenExchangeNatIso u' (𝟙 X') a' ha' j' H' (𝟙 X') (E ⋙ pullPlus (smallEtalePullback vX))
          hE').inv.app x := by
    rw [← cancel_mono ((lerayOpenExchangeNatIso u' (𝟙 X') a' ha' j' H' (𝟙 X')
      (E ⋙ pullPlus (smallEtalePullback vX)) hE').hom.app x)]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_app, Category.comp_id]
    simpa only [Category.assoc] using fx.symm
  rw [Functor.map_comp, Category.assoc]
  erw [nσ, ← I, reassoc_of% fx', ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

private lemma assemble2 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (Gf : 𝒞 ⥤ 𝒟)
    {X0 X1 X1' X2 X2' Z0 Z1 Z1' : 𝒟} {Y0 Y1 Y2 Y3 Y4 Y5 : 𝒞} {vC : X0 ⟶ X1} {i1 : X1 ⟶ X1'}
    {vRb : X1' ⟶ X2'} {vRs : X2' ⟶ X2} {θpY : X2 ⟶ Gf.obj Y1} {θpX : X1 ⟶ Gf.obj Y0} {f' : Y0 ⟶ Y1}
    {σj : Y1 ⟶ Y2} {θa : Y0 ⟶ Y3} {σ' : Y3 ⟶ Y4} {rb : Y4 ⟶ Y5} {rs : Y5 ⟶ Y2} {θap : X0 ⟶ Z0}
    {Rσ : Z0 ⟶ Z1} {C'' : Z1 ⟶ Z1'} {i2 : Z1' ⟶ Gf.obj Y4} {C' : Z0 ⟶ Gf.obj Y3}
    (N1 : i1 ≫ vRb ≫ vRs ≫ θpY = θpX ≫ Gf.map f') (D : vC ≫ θpX ≫ Gf.map θa = θap ≫ C')
    (N2 : Rσ ≫ C'' ≫ i2 = C' ≫ Gf.map σ') (core : f' ≫ σj = θa ≫ σ' ≫ rb ≫ rs) :
    vC ≫ i1 ≫ vRb ≫ vRs ≫ θpY ≫ Gf.map σj = θap ≫ Rσ ≫ C'' ≫ i2 ≫ Gf.map rb ≫ Gf.map rs := by
  rw [reassoc_of% N1, ← Functor.map_comp, core, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    reassoc_of% D, reassoc_of% N2]

set_option backward.isDefEq.respectTransparency.types false in

/-- The comparison along a dominating model commutes with base change -/
theorem _root_.solution (ha : LocallyProjective k a) (ha' : LocallyProjective k a')
    (H : IsPullback u (𝟙 X) a j) (H' : IsPullback u' (𝟙 X') a' j') (hj : IsPullback vX j' j vP)
    (hu : IsPullback vX u' u vT) (wA : vT ≫ a = a' ≫ vP) (wP : vP ≫ p = p' ≫ v)
    (wAP : vT ≫ (a ≫ p) = (a' ≫ p') ≫ v) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX))) (x : D) :
    (pullPlus (smallEtalePullback v)).map ((lerayDominatedNatIso j p a ha u H E hE).hom.app x) ≫
        (lerayShriekBaseChange hj wP).app (E.obj x) =
      (lerayShriekBaseChange hu wAP).app (E.obj x) ≫
        (lerayDominatedNatIso j' p' a' ha' u' H' (E ⋙ pullPlus (smallEtalePullback vX)) hE').hom.app x := by
  rw [dom_hom_app, dom_hom_app, lerayShriekBaseChange_app, lerayShriekBaseChange_app]
  simp only [eqToHom_refl, NatTrans.id_app, Functor.map_comp, Category.assoc]
  have N1 := (derivedBaseChange wP).naturality
    ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).inv.app x ≫
      (pullPlus (shriek j)).map ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app (E.obj x)))
  simp only [Functor.comp_map] at N1
  have Dv := derivedBaseChange_vcomp_app wA wP wAP ((pullPlus (shriek u)).obj (E.obj x))
  have N2 := (derivedPushCompositionNatIso a' p').hom.naturality
    ((shriekBaseChangePlus hu).hom.app (E.obj x))
  simp only [Functor.comp_map] at N2
  have co := core ha ha' H H' hj hu wA E hE hE' x
  have N1' : (pullPlus (smallEtalePullback v)).map ((derivedPush p).map (𝟙 _)) ≫
      (pullPlus (smallEtalePullback v)).map
        ((derivedPush p).map ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).inv.app x)) ≫
      (pullPlus (smallEtalePullback v)).map ((derivedPush p).map ((pullPlus (shriek j)).map
        ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app (E.obj x)))) ≫
      (derivedBaseChange wP).app ((pullPlus (shriek j)).obj (E.obj x)) =
      (derivedBaseChange wP).app _ ≫ (derivedPush p').map ((pullPlus (smallEtalePullback vP)).map
        ((lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).inv.app x ≫
          (pullPlus (shriek j)).map
            ((WeilConjectures.PoincareDuality.TraceFK.shriekPushId X).hom.app (E.obj x)))) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    refine (Category.id_comp _).trans ?_
    rw [← Functor.map_comp_assoc, ← Functor.map_comp]
    exact N1
  have N2' : (derivedPush (a' ≫ p')).map ((shriekBaseChangePlus hu).hom.app (E.obj x)) ≫
      (derivedPushCompositionNatIso a' p').hom.app _ ≫ (derivedPush p').map (𝟙 _) =
      (derivedPushCompositionNatIso a' p').hom.app _ ≫
        (derivedPush p').map ((derivedPush a').map ((shriekBaseChangePlus hu).hom.app (E.obj x))) := by
    rw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    exact N2
  exact assemble2 (derivedPush p') N1' Dv N2' co

end WeilConjectures.Etale
end

end
