-- Prove2me | solution 1 for WeilConjectures.Homological.lerayProjectiveCompositionNatIso_shiftCompatAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:20.784972+00:00
-- url     : https://prove2.me/submissions/52af121b-df4a-4d8c-8191-ac602c84caa5

import Mathlib
import Theorems.hex_32.hex_4c.Thm_WeilConjectures_Homological_ShiftStep_Compat_app
import Theorems.hex_df.hex_89.Thm_WeilConjectures_Homological_ShiftStep_Compat_refl
import Theorems.hex_32.hex_f2.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_inv
import Theorems.hex_a2.hex_d8.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_map
import Theorems.hex_6f.hex_26.Thm_WeilConjectures_Homological_ShiftStep_CompatAt_trans
import Theorems.hex_ca.hex_1e.Thm_WeilConjectures_Homological_lerayDominatedNatIso_shiftCompatAt
import Theorems.hex_e2.hex_2c.Thm_WeilConjectures_Homological_lerayIndependentNatIso_shiftCompatAt
import Theorems.hex_fa.hex_a7.Thm_WeilConjectures_Homological_lerayThroughOpenNatIso_shiftCompatAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayProjectiveCompositionNatIso_shiftCompatAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayIndependentNatIso LerayLevelDiagram lerayCompactificationGraph lerayProjectiveCompositionNatIso)
open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)
open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
open private WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr from Definitions.hex_1c.hex_da.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNat

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayCompNat

private theorem shd10_compatAt_isoInv {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ]
    {Φ Ψ : 𝒞 ⥤ 𝒟} {σ : ShiftStep Φ} {σ' : ShiftStep Ψ} {K : 𝒞} {f1 : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)}
    {f0 : Φ.obj K ⟶ Ψ.obj K} (h : ShiftStep.CompatAt σ σ' K f1 f0)
    (e1 : Φ.obj (K⟦(1 : ℤ)⟧) ≅ Ψ.obj (K⟦(1 : ℤ)⟧)) (e0 : Φ.obj K ≅ Ψ.obj K) (hf1 : f1 = e1.hom := by rfl)
    (hf0 : f0 = e0.hom := by rfl) : ShiftStep.CompatAt σ' σ K e1.inv e0.inv := by
  subst hf1 hf0
  have := ShiftStep.CompatAt.inv h
  simpa using this

private theorem shd10_eqv {X T S : Scheme.{0}} (u₁ u₂ : X ⟶ T) [IsOpenImmersion u₁] [IsOpenImmersion u₂]
    (hu : u₁ = u₂) {p₁ p₂ : T ⟶ S} (hp : p₁ = p₂) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (x : D)
    (h1 : (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb u₁ p₁ = (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb u₂ p₂)
    (h0 : E ⋙ lerayShriekAb u₁ p₁ = E ⋙ lerayShriekAb u₂ p₂) :
    ShiftStep.CompatAt
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek u₂))) (rfShift (smallEtalePushforward p₂)))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek u₁))) (rfShift (smallEtalePushforward p₁)))
      (E.obj x) ((eqToIso h1).inv.app x) ((eqToIso h0).inv.app x) := by
  subst hu hp
  simp [ShiftStep.CompatAt]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem shd10_core {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}} {w : S ⟶ Spec (.of K)}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r] (hr : LocallyProjective K r)
    (G : WeilConjectures.PoincareDuality.TraceFK.LerayCompactificationGraph w j p k q (i ≫ r))
    {Pb : Scheme.{0}} (t : Pb ⟶ G.T) [IsOpenImmersion t] (s : Pb ⟶ Y) [IsProper s] (hs : LocallyProjective K s)
    (H : IsPullback t s G.b k) (v : X ⟶ Pb) [IsOpenImmersion v] (h₁ : v ≫ t = G.u) (h₂ : v ≫ s = i ≫ r)
    (wY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType (s ≫ wY)] [LocallyOfFiniteType (r ≫ wY)]
    [TopologicalSpace.NoetherianSpace X] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D)
    (hu0 : E ⋙ lerayShriekAb (v ≫ t) (G.b ≫ q) = E ⋙ lerayShriekAb G.u (G.a ≫ p))
    (hu1 : (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb (v ≫ t) (G.b ≫ q) =
      (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb G.u (G.a ≫ p)) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q)))) (E.obj x)
      ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).inv.app x ≫ (eqToIso hu1).inv.app x ≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) ≪≫
          (Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) (lerayShriekAb k q) ≪≫
          Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb i r) (lerayShriekAb k q)).hom.app x)
      ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).inv.app x ≫ (eqToIso hu0).inv.app x ≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q E hE) ≪≫
          (Functor.associator E (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ E hE) (lerayShriekAb k q) ≪≫
          Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q)).hom.app x) := by
  have p1 := shd10_compatAt_isoInv
    (lerayDominatedNatIso_shiftCompatAt j p G.a G.leftProjective G.u G.leftSquare E hE hE1 x)
    ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).app x) ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).app x)
  have p2 := shd10_eqv (v ≫ t) G.u h₁ G.overBase.symm E x hu1 hu0
  have p3 := lerayThroughOpenNatIso_shiftCompatAt t s G.b G.rightProjective k H v q E hE hE1 x
  have p4 := (ShiftStep.Compat.refl (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek v))) (rfShift (smallEtalePushforward s))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))))).app (E.obj x)
  have p5 := ShiftStep.CompatAt.map (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q)))
    (lerayIndependentNatIso_shiftCompatAt wY v s i r hs hr h₂ E hE hE1 x)
  have p6 := (ShiftStep.Compat.refl (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))))).app (E.obj x)
  exact p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6))))

private theorem shd10_core2 {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}} {w : S ⟶ Spec (.of K)}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r] (hr : LocallyProjective K r)
    (G : WeilConjectures.PoincareDuality.TraceFK.LerayCompactificationGraph w j p k q (i ≫ r))
    {Pb : Scheme.{0}} (t : Pb ⟶ G.T) [IsOpenImmersion t] (s : Pb ⟶ Y) [IsProper s] (hs : LocallyProjective K s)
    (H : IsPullback t s G.b k) (v : X ⟶ Pb) [IsOpenImmersion v] (h₁ : v ≫ t = G.u) (h₂ : v ≫ s = i ≫ r)
    (wY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType (s ≫ wY)] [LocallyOfFiniteType (r ≫ wY)]
    [TopologicalSpace.NoetherianSpace X] {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D)
    (hu0 : E ⋙ lerayShriekAb (v ≫ t) (G.b ≫ q) = E ⋙ lerayShriekAb G.u (G.a ≫ p))
    (hu1 : (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb (v ≫ t) (G.b ≫ q) =
      (E ⋙ shiftFunctor _ (1 : ℤ)) ⋙ lerayShriekAb G.u (G.a ≫ p)) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q)))) (E.obj x)
      (((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).symm ≪≫ (eqToIso hu1).symm ≪≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) ≪≫
          (Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) (lerayShriekAb k q) ≪≫
          Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb i r) (lerayShriekAb k q))).hom.app x)
      (((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).symm ≪≫ (eqToIso hu0).symm ≪≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q E hE) ≪≫
          (Functor.associator E (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ E hE) (lerayShriekAb k q) ≪≫
          Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q))).hom.app x) := by
  have hc1 : ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).symm ≪≫ (eqToIso hu1).symm ≪≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) ≪≫
          (Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) (lerayShriekAb k q) ≪≫
          Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb i r) (lerayShriekAb k q))).hom =
      (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).inv ≫ (eqToIso hu1).inv ≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) ≪≫
          (Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ (E ⋙ shiftFunctor _ (1 : ℤ)) hE1) (lerayShriekAb k q) ≪≫
          Functor.associator (E ⋙ shiftFunctor _ (1 : ℤ)) (lerayShriekAb i r) (lerayShriekAb k q)).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom]
  have hc0 : ((WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).symm ≪≫ (eqToIso hu0).symm ≪≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q E hE) ≪≫
          (Functor.associator E (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ E hE) (lerayShriekAb k q) ≪≫
          Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q))).hom =
      (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E hE).inv ≫ (eqToIso hu0).inv ≫
        ((WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso t s G.b G.rightProjective k H v q E hE) ≪≫
          (Functor.associator E (lerayShriekAb v s) (lerayShriekAb k q)).symm ≪≫
          Functor.isoWhiskerRight (lerayIndependentNatIso wY v s i r hs hr h₂ E hE) (lerayShriekAb k q) ≪≫
          Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q)).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom]
  rw [hc1, hc0, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app]
  exact shd10_core j p k q i r hr G t s hs H v h₁ h₂ wY E hE hE1 x hu0 hu1

private theorem shd10_eq_def {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r] [LocallyOfFiniteType (p ≫ w)]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] (hp : LocallyProjective K p)
    (hq : LocallyProjective K q) (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    [IsProper (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k)]
    (hs : LocallyProjective K (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k))
    [IsOpenImmersion (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose]
    (h₂ : (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose ≫ pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k = i ≫ r)
    [LocallyOfFiniteType (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k ≫ k ≫ q ≫ w)] [LocallyOfFiniteType (r ≫ k ≫ q ≫ w)]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hu : E ⋙ lerayShriekAb ((lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose ≫ pullback.fst (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) ((lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b ≫ q) =
      E ⋙ lerayShriekAb (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).u ((lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).a ≫ p)) :
    lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE =
      (WeilConjectures.PoincareDuality.TraceFK.lerayDominatedNatIso j p (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).a (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).leftProjective (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).u
        (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).leftSquare E hE).symm ≪≫ (eqToIso hu).symm ≪≫
      (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k)
        (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).rightProjective k (IsPullback.of_hasPullback (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose q E hE ≪≫
        (Functor.associator E (lerayShriekAb (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k)) (lerayShriekAb k q)).symm ≪≫
        Functor.isoWhiskerRight (lerayIndependentNatIso (k ≫ q ≫ w) (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) i r hs hr h₂ E hE)
          (lerayShriekAb k q) ≪≫
        Functor.associator E (lerayShriekAb i r) (lerayShriekAb k q)) :=
  rfl

/-- The Leray composition isomorphism is compatible with the shift step at each object -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r] [LocallyOfFiniteType (p ≫ w)]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] (hp : LocallyProjective K p)
    (hq : LocallyProjective K q) (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D : Type*}
    [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hE1 : LerayLevelDiagram (E ⋙ shiftFunctor _ (1 : ℤ))) (x : D) :
    ShiftStep.CompatAt (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p))) (ShiftStep.comp (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r))) (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q)))) (E.obj x)
      ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (E ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x)
      ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE).hom.app x) := by
  have hs : LocallyProjective K (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) := by
    have e := locallyProjective_comp_closed (pullbackSymmetry (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k).hom
      (locallyProjective_pullback_fst k (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b (q ≫ w) (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  have : IsProper (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsOpenImmersion (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose := (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose_spec.1
  have h₁ : (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose ≫ pullback.fst (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k = (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).u := (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose_spec.2.1
  have h₂ : (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose ≫ pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k = i ≫ r := (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose_spec.2.2
  have : LocallyOfFiniteType (k ≫ q ≫ w) := inferInstanceAs (LocallyOfFiniteType (k ≫ (q ≫ w)))
  have : LocallyOfFiniteType (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k ≫ k ≫ q ≫ w) := inferInstance
  have : LocallyOfFiniteType (r ≫ k ≫ q ≫ w) := inferInstance
  rw [shd10_eq_def w j p k q i r hp hq hr h hs h₂ E hE
      (by rw [WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr h₁, (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).overBase]),
    shd10_eq_def w j p k q i r hp hq hr h hs h₂ (E ⋙ shiftFunctor _ (1 : ℤ)) hE1
      (by rw [WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr h₁, (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).overBase])]
  exact shd10_core2 j p k q i r hr (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h) (pullback.fst (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) (pullback.snd (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) hs
    (IsPullback.of_hasPullback (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).b k) (lerayCompactificationGraph w j p k q (i ≫ r) hp hq h).exists_open_model.choose h₁ h₂ (k ≫ q ≫ w) E hE hE1 x _ _

end WeilConjectures.Homological
end

end
