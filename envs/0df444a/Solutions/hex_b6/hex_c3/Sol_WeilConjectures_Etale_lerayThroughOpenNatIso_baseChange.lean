-- Prove2me | solution 1 for WeilConjectures.Etale.lerayThroughOpenNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:17.823745+00:00
-- url     : https://prove2.me/submissions/e8db2a51-a049-4d10-97dd-97f35322fc70

import Mathlib
import Definitions.hex_4b.hex_df.Def_WeilConjectures_Etale_LerayDominatedNatIsoBaseChangeDefs
import Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
import Theorems.hex_cd.hex_4c.Thm_WeilConjectures_Etale_OpenProperExchange_openProperExchange_eq_lerayOpenExchange
import Theorems.hex_95.hex_e1.Thm_WeilConjectures_Etale_derivedBaseChange_vcomp_app
import Theorems.hex_80.hex_b2.Thm_WeilConjectures_Etale_openProperExchange_baseChange

attribute [local instance] WeilConjectures.Etale.o3bc5gShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayThroughOpenNatIso_baseChange`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

set_option backward.isDefEq.respectTransparency.types false in
private theorem openProperExchange_app_id {U P₀ X₀ V Y : Scheme.{0}} (jP : P₀ ⟶ X₀) [IsOpenImmersion jP]
    (r : P₀ ⟶ V) (g : X₀ ⟶ Y) (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P₀) [IsOpenImmersion j] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (x : D) :
    (OpenProperExchange.openProperExchange jP r g jV H j E).app x =
      (OpenProperExchange.openProperExchange jP r g jV H j (𝟭 _)).app (E.obj x) := by
  simp [OpenProperExchange.openProperExchange, OpenProperExchange.adjunctionExchange]

private lemma assemble {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (Gf : 𝒞 ⥤ 𝒟)
    {X0 X1 X2 Z0 Z1 : 𝒟} {Y0 Y1 Y2 Y3 Y4 : 𝒞} {vC : X0 ⟶ X1} {vRf : X1 ⟶ X2}
    {θpY : X2 ⟶ Gf.obj Y1} {θpX : X1 ⟶ Gf.obj Y0} {f' : Y0 ⟶ Y1} {σj : Y1 ⟶ Y2} {θa : Y0 ⟶ Y3}
    {σ' : Y3 ⟶ Y4} {rest : Y4 ⟶ Y2} {θap : X0 ⟶ Z0} {Rσ : Z0 ⟶ Z1} {C'' : Z1 ⟶ Gf.obj Y4}
    {C' : Z0 ⟶ Gf.obj Y3}
    (N1 : vRf ≫ θpY = θpX ≫ Gf.map f') (D : vC ≫ θpX ≫ Gf.map θa = θap ≫ C')
    (N2 : Rσ ≫ C'' = C' ≫ Gf.map σ') (core : f' ≫ σj = θa ≫ σ' ≫ rest) :
    vC ≫ vRf ≫ θpY ≫ Gf.map σj = θap ≫ Rσ ≫ C'' ≫ Gf.map rest := by
  rw [reassoc_of% N1, ← Functor.map_comp, core, Functor.map_comp, Functor.map_comp,
    reassoc_of% D, reassoc_of% N2]

variable {k : Type} [Field k] [PerfectField k]
  {X T P Q Y S X' T' P' Q' Y' S' : Scheme.{0}} {t : T ⟶ P} [IsOpenImmersion t] {s : T ⟶ Y} {b : P ⟶ Q}
  [IsProper b] {kk : Y ⟶ Q} [IsOpenImmersion kk] {v : X ⟶ T} [IsOpenImmersion v] {q : Q ⟶ S}
  {t' : T' ⟶ P'} [IsOpenImmersion t'] {s' : T' ⟶ Y'} {b' : P' ⟶ Q'} [IsProper b'] {kk' : Y' ⟶ Q'}
  [IsOpenImmersion kk'] {v' : X' ⟶ T'} [IsOpenImmersion v'] {q' : Q' ⟶ S'}
  {vX : X' ⟶ X} {vT : T' ⟶ T} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vS : S' ⟶ S}

set_option backward.isDefEq.respectTransparency.types false in
private theorem throughOpen_hom_app (hb : LocallyProjective k b) (H : IsPullback t s b kk) {D : Type*}
    [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (x : D) :
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb kk H v q E hE).hom.app x =
      (derivedPushCompositionNatIso b q).hom.app ((pullPlus (shriek (v ≫ t))).obj (E.obj x)) ≫
        (derivedPush q).map ((lerayOpenExchangeNatIso t s b hb kk H v E hE).inv.app x) := by
  simp [WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso]
  exact Category.id_comp _

private lemma assemble3 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (Gf : 𝒞 ⥤ 𝒟)
    {X0 X1 X2 Z0 Z1 : 𝒟} {Y0 Y1 Y1' Y2 Y3 Y4 : 𝒞} {vC : X0 ⟶ X1} {vRf : X1 ⟶ X2}
    {θpY : X2 ⟶ Gf.obj Y1} {θpX : X1 ⟶ Gf.obj Y0} {f' : Y0 ⟶ Y1} {σ1 : Y1 ⟶ Y1'} {σ2 : Y1' ⟶ Y2}
    {θa : Y0 ⟶ Y3} {σ' : Y3 ⟶ Y4} {rest : Y4 ⟶ Y2} {θap : X0 ⟶ Z0} {Rσ : Z0 ⟶ Z1}
    {C'' : Z1 ⟶ Gf.obj Y4} {C' : Z0 ⟶ Gf.obj Y3}
    (N1 : vRf ≫ θpY = θpX ≫ Gf.map f') (D : vC ≫ θpX ≫ Gf.map θa = θap ≫ C')
    (N2 : Rσ ≫ C'' = C' ≫ Gf.map σ') (core : f' ≫ σ1 ≫ σ2 = θa ≫ σ' ≫ rest) :
    vC ≫ vRf ≫ θpY ≫ Gf.map σ1 ≫ Gf.map σ2 = θap ≫ Rσ ≫ C'' ≫ Gf.map rest := by
  rw [← Functor.map_comp]
  exact assemble Gf N1 D N2 core

set_option backward.isDefEq.respectTransparency.types false in
private theorem core (hb : LocallyProjective k b) (hb' : LocallyProjective k b')
    (H : IsPullback t s b kk) (H' : IsPullback t' s' b' kk') (hv : IsPullback vX v' v vT)
    (htP : IsPullback vT t' t vP) (hk : IsPullback vY kk' kk vQ) (wb : vP ≫ b = b' ≫ vQ)
    (ws : vT ≫ s = s' ≫ vY) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX))) (x : D) :
    (pullPlus (smallEtalePullback vQ)).map ((lerayOpenExchangeNatIso t s b hb kk H v E hE).inv.app x) ≫
        (shriekBaseChangePlus hk).hom.app ((lerayShriekAb v s).obj (E.obj x)) ≫
        (pullPlus (shriek kk')).map ((derivedBaseChange ws).app ((pullPlus (shriek v)).obj (E.obj x)) ≫
          (derivedPush s').map ((shriekBaseChangePlus hv).hom.app (E.obj x))) =
      (derivedBaseChange wb).app ((pullPlus (shriek (v ≫ t))).obj (E.obj x)) ≫
        (derivedPush b').map ((shriekBaseChangePlus (hv.paste_vert htP)).hom.app (E.obj x)) ≫
        (lerayOpenExchangeNatIso t' s' b' hb' kk' H' v' (E ⋙ pullPlus (smallEtalePullback vX))
          hE').inv.app x := by
  have fx := openProperExchange_baseChange H H' hv htP hk wb ws (E.obj x)
  have sq := congr_app (OpenProperExchange.openProperExchange_eq_lerayOpenExchange t s b hb kk H v E hE) x
  have sq' := congr_app (OpenProperExchange.openProperExchange_eq_lerayOpenExchange t' s' b' hb' kk' H'
    v' (E ⋙ pullPlus (smallEtalePullback vX)) hE') x
  rw [openProperExchange_app_id] at sq sq'
  rw [sq] at fx
  erw [sq'] at fx
  rw [← cancel_mono ((lerayOpenExchangeNatIso t' s' b' hb' kk' H' v'
    (E ⋙ pullPlus (smallEtalePullback vX)) hE').hom.app x)]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id, ← fx, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency.types false in

/-- The comparison through an open subset commutes with base change -/
theorem _root_.solution (hb : LocallyProjective k b) (hb' : LocallyProjective k b')
    (H : IsPullback t s b kk) (H' : IsPullback t' s' b' kk') (hv : IsPullback vX v' v vT)
    (htP : IsPullback vT t' t vP) (hk : IsPullback vY kk' kk vQ) (wb : vP ≫ b = b' ≫ vQ)
    (ws : vT ≫ s = s' ≫ vY) (wq : vQ ≫ q = q' ≫ vS) (wbq : vP ≫ (b ≫ q) = (b' ≫ q') ≫ vS)
    {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX))) (x : D) :
    (pullPlus (smallEtalePullback vS)).map
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s b hb kk H v q E hE).hom.app x) ≫
        (lerayShriekBaseChange hk wq).app ((lerayShriekAb v s).obj (E.obj x)) ≫
        (lerayShriekAb kk' q').map ((lerayShriekBaseChange hv ws).app (E.obj x)) =
      (lerayShriekBaseChange (hv.paste_vert htP) wbq).app (E.obj x) ≫
        (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t' s' b' hb' kk' H' v' q'
          (E ⋙ pullPlus (smallEtalePullback vX)) hE').hom.app x := by
  rw [throughOpen_hom_app, throughOpen_hom_app, lerayShriekBaseChange_app, lerayShriekBaseChange_app,
    lerayShriekBaseChange_app]
  have N1 := (derivedBaseChange wq).naturality
    ((lerayOpenExchangeNatIso t s b hb kk H v E hE).inv.app x)
  simp only [Functor.comp_map] at N1
  have Dv := derivedBaseChange_vcomp_app wb wq wbq ((pullPlus (shriek (v ≫ t))).obj (E.obj x))
  have N2 := (derivedPushCompositionNatIso b' q').hom.naturality
    ((shriekBaseChangePlus (hv.paste_vert htP)).hom.app (E.obj x))
  simp only [Functor.comp_map] at N2
  have co := core hb hb' H H' hv htP hk wb ws E hE hE' x
  rw [(pullPlus (smallEtalePullback vS)).map_comp]
  simp only [Category.assoc]
  exact assemble3 (derivedPush q') N1 Dv N2 co

end WeilConjectures.Etale
end

end
