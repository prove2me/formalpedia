-- Prove2me | solution 1 for WeilConjectures.Homological.openShriekAdjunction_commShift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:31:27.752542+00:00
-- url     : https://prove2.me/submissions/01302d22-cf7d-4dec-ae15-94af52b34ca7

import Mathlib
import Theorems.hex_c5.hex_a0.Thm_WeilConjectures_Homological_exactDerivedAdjunction_commShift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.openShriekAdjunction_commShift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)

open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Homological

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsLerayOpenAdj

/-- The derived adjunction $j_!\dashv j^*$ for an open immersion is compatible with shifts -/
theorem _root_.solution {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).CommShift ℤ := by
  refine Adjunction.CommShift.mk' _ _ ?_
  have := exactDerivedAdjunction_commShift (shriekAdj j)
  let ι₁ : DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤ DerivedCategory (SmallEtaleAbelianSheaf X) :=
    DerivedCategory.Plus.ι
  have hw : Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).unit ι₁ =
      (Functor.leftUnitor ι₁).hom ≫ (Functor.rightUnitor ι₁).inv ≫
        Functor.whiskerLeft ι₁ (exactDerivedAdjunction (shriekAdj j)).unit ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (WeilConjectures.TraceFormula.Additivity.pullPlusιIso (shriek j)).inv
          (restr j).mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (pullPlus (shriek j))
          (WeilConjectures.TraceFormula.Additivity.pullPlusιIso (restr j)).inv ≫
        (Functor.associator _ _ _).inv := by
    ext L
    simp only [Functor.whiskerLeft_app, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    unfold WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    erw [Category.id_comp]
    rfl
  have : NatTrans.CommShift
      (Functor.whiskerRight (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction j).unit ι₁) ℤ := by
    rw [hw]
    infer_instance
  exact WeilConjectures.TraceFormula.Additivity.natTransCommShift_of_whiskerRight ι₁ _

end WeilConjectures.Homological
end

end
