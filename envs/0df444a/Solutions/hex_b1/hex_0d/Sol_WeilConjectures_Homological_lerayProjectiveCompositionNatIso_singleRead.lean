-- Prove2me | solution 1 for WeilConjectures.Homological.lerayProjectiveCompositionNatIso_singleRead
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:01.911847+00:00
-- url     : https://prove2.me/submissions/475fdc74-320d-452e-9cc8-27a63fb3f930

import Mathlib
import Definitions.hex_1c.hex_15.Def_WeilConjectures_Homological_ShiftStep_IsIsoRfShift
import Theorems.hex_31.hex_46.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_natural
import Theorems.hex_6b.hex_6e.Thm_WeilConjectures_Homological_ShiftStep_singleRead_comm
import Theorems.hex_ae.hex_e4.Thm_WeilConjectures_Homological_lerayProjectiveCompositionNatIso_shiftCompatAt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.lerayProjectiveCompositionNatIso_singleRead`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus rfShift)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayCompNat

/-- The Leray composition isomorphism is compatible with shifted readings -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S)
    [IsProper q] (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r] [LocallyOfFiniteType (p ≫ w)]
    [LocallyOfFiniteType (q ≫ w)] [TopologicalSpace.NoetherianSpace X] (hp : LocallyProjective K p)
    (hq : LocallyProjective K q) (hr : LocallyProjective K r) (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D : Type*}
    [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hS : ∀ a : ℤ, LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor _ a)) (n m : ℕ) (x : D) :
    (DerivedCategory.Plus.homologyFunctor _ ((n : ℤ) + (m : ℤ))).map
        ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
          (G ⋙ DerivedCategory.Plus.singleFunctor _ (n : ℤ)) (hS n)).hom.app x) ≫
      (ShiftStep.singleRead (ShiftStep.comp
        (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r)))
        (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))))
        n m).hom.app (G.obj x) =
    (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j)))
        (rfShift (smallEtalePushforward p))) n m).hom.app (G.obj x) ≫
      (DerivedCategory.Plus.homologyFunctor _ (m : ℤ)).map
        ((lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
          (G ⋙ DerivedCategory.Plus.singleFunctor _ 0) (hS 0)).hom.app x) := by
  have hlev : ∀ (E E' : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)), (∀ y, E.obj y ≅ E'.obj y) →
      LerayLevelDiagram E' → LerayLevelDiagram E := by
    intro E E' e hE' y
    obtain ⟨a, ha, L, ⟨f⟩⟩ := hE' y
    exact ⟨a, ha, L, ⟨e y ≪≫ f⟩⟩
  refine ShiftStep.singleRead_comm
    (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j))) (rfShift (smallEtalePushforward p)))
    (ShiftStep.comp
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek i))) (rfShift (smallEtalePushforward r)))
      (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek k))) (rfShift (smallEtalePushforward q))))
    (G.obj x)
    (fun a => (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
      (G ⋙ DerivedCategory.Plus.singleFunctor _ a) (hS a)).hom.app x) ?_ n m
  intro t
  have hE1 : LerayLevelDiagram
      ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((t : ℤ) + 1)) ⋙ shiftFunctor _ (1 : ℤ)) :=
    hlev ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((t : ℤ) + 1)) ⋙ shiftFunctor _ (1 : ℤ))
      (G ⋙ DerivedCategory.Plus.singleFunctor _ (t : ℤ)) (fun y => ((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (t : ℤ) ((t : ℤ) + 1)
      (by omega)).app (G.obj y)) (hS t)
  have hd := lerayProjectiveCompositionNatIso_shiftCompatAt w j p k q i r hp hq hr h
    (G ⋙ DerivedCategory.Plus.singleFunctor _ ((t : ℤ) + 1)) (hS _) hE1 x
  have hn := WeilConjectures.Etale.lerayProjectiveCompositionNatIso_natural w j p k q i r hp hq hr h
    ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((t : ℤ) + 1)) ⋙ shiftFunctor _ (1 : ℤ))
    (G ⋙ DerivedCategory.Plus.singleFunctor _ (t : ℤ)) hE1 (hS t)
    (Functor.whiskerLeft G ((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (t : ℤ) ((t : ℤ) + 1)
      (by omega)).hom)
  have hnx : (lerayShriekAb j p).map (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (t : ℤ) ((t : ℤ) + 1)
        (by omega)).hom.app (G.obj x)) ≫
      (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
        (G ⋙ DerivedCategory.Plus.singleFunctor _ (t : ℤ)) (hS t)).hom.app x =
      (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
        ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((t : ℤ) + 1)) ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x ≫
      (lerayShriekAb i r ⋙ lerayShriekAb k q).map (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (t : ℤ)
        ((t : ℤ) + 1) (by omega)).hom.app (G.obj x)) :=
    congrArg (fun τ => NatTrans.app τ x) hn
  have key : (lerayShriekAb j p).map (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (t : ℤ) ((t : ℤ) + 1)
        (by omega)).hom.app (G.obj x)) ≫
      (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
        (G ⋙ DerivedCategory.Plus.singleFunctor _ (t : ℤ)) (hS t)).hom.app x ≫
      (lerayShriekAb i r ⋙ lerayShriekAb k q).map (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (t : ℤ)
        ((t : ℤ) + 1) (by omega)).inv.app (G.obj x)) =
      (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h
        ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((t : ℤ) + 1)) ⋙ shiftFunctor _ (1 : ℤ)) hE1).hom.app x := by
    rw [← Category.assoc, hnx, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  unfold ShiftStep.CompatAt at hd ⊢
  rw [← key] at hd
  exact hd

end WeilConjectures.Homological
end

end
