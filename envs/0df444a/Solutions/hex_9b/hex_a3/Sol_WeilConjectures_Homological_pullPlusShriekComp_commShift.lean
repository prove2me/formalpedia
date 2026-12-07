-- Prove2me | solution 1 for WeilConjectures.Homological.pullPlusShriekComp_commShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:35:00.609295+00:00
-- url     : https://prove2.me/submissions/f6d90b84-ea4b-46df-a7df-07c152fd7f3b

import Mathlib
import Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
import Theorems.hex_1d.hex_dd.Thm_WeilConjectures_Homological_derivedCompIso_commShift
import Theorems.hex_9e.hex_97.Thm_WeilConjectures_Homological_derivedNatIso_commShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.pullPlusShriekComp_commShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedNatIso derivedCompIso)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayExchange

/-- The composition isomorphism of extensions by zero commutes with shifts -/
theorem _root_.solution {U P X : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (k : P ⟶ X) [IsOpenImmersion k] :
    NatTrans.CommShift (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).hom ℤ := by
  have := derivedNatIso_commShift (shriekCompIso j k)
  have := derivedCompIso_commShift (shriek j) (shriek k)
  let ι : DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤ DerivedCategory (SmallEtaleAbelianSheaf X) :=
    DerivedCategory.Plus.ι
  let ιU : DerivedCategory.Plus (SmallEtaleAbelianSheaf U) ⥤ DerivedCategory (SmallEtaleAbelianSheaf U) :=
    DerivedCategory.Plus.ι
  have hw2 : Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).hom ι =
      (Functor.isoWhiskerLeft ιU
        (derivedNatIso (shriekCompIso j k) ≪≫ (derivedCompIso (shriek j) (shriek k)).symm)).hom := by
    unfold WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
    exact ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).map_preimage _
  have hw3 : Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).hom ι =
      (pullPlusιIso (shriek (j ≫ k))).hom ≫
        Functor.whiskerLeft ιU ((derivedNatIso (shriekCompIso j k)).hom ≫
          (derivedCompIso (shriek j) (shriek k)).inv) ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (pullPlusιIso (shriek j)).inv (shriek k).mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (pullPlus (shriek j)) (pullPlusιIso (shriek k)).inv ≫
        (Functor.associator _ _ _).inv := by
    rw [hw2]
    ext L
    simp [ObjectProperty.liftCompιIso]
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  have : NatTrans.CommShift
      (Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp j k).hom ι) ℤ := by
    rw [hw3]
    infer_instance
  exact WeilConjectures.TraceFormula.Additivity.natTransCommShift_of_whiskerRight ι _

end WeilConjectures.Homological
end

end
