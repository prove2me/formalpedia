-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenRestrict_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:22.636609+00:00
-- url     : https://prove2.me/submissions/cd58ad31-eeff-46bf-8f2e-0cb08ef9c912

import Mathlib
import Definitions.hex_d5.hex_00.Def_WeilConjectures_Etale_LerayOpenRestrictIdNormalizeDefs

attribute [local instance] WeilConjectures.Etale.sq1eShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenRestrict_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (derivedPushOpenBaseChangeNatIso openShriekUnitNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict

/-- Components of the derived open restriction -/
theorem _root_.solution {U P X V Y : Scheme.{0}}
    (jP : P ⟶ X) [IsOpenImmersion jP] (r : P ⟶ V) (g : X ⟶ Y)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) :
    (lOR jP r g jV H j).hom.app M =
      (derivedPushOpenBaseChangeNatIso jP r g jV H).hom.app ((pullPlus (shriek (j ≫ jP))).obj M) ≫
        (derivedPush r).map ((pullPlus (restr jP)).map ((pPSC j jP).hom.app M)) ≫
        (derivedPush r).map ((openShriekUnitNatIso jP).inv.app ((pullPlus (shriek j)).obj M)) := by
  delta WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Iso.symm_hom, Functor.leftUnitor_hom_app, Functor.comp_map,
    Category.id_comp]
  exact congrArg _ (congrArg _ (Category.comp_id _))

end WeilConjectures.Etale
end

end
