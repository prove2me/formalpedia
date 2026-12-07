-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenExchangeNatIso_inv_restr
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:37.085178+00:00
-- url     : https://prove2.me/submissions/08ef0441-ecf6-42db-b1ef-371fe4cf57f3

import Mathlib
import Definitions.hex_67.hex_e8.Def_WeilConjectures_Etale_LerayOpenExchangeNatIsoInvRestrDefs
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy

attribute [local instance] WeilConjectures.Etale.l2kShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenExchangeNatIso_inv_restr`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayOpenExchangeNatIso LerayLevelDiagram openShriekCounitNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local notation "oSA" => WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction
local notation "lOR" => WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict

/-- Restriction to the open subset of the open–proper exchange isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X T P Q Y : Scheme.{0}}
    (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y) (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b)
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (x : D) :
    (pullPlus (restr k)).map ((lerayOpenExchangeNatIso t s b hb k H v E hE).inv.app x) =
      (lOR t s b k H v).hom.app (E.obj x) ≫ (oSA k).unit.app ((lerayShriekAb v s).obj (E.obj x)) := by
  have hb' : (lerayOpenExchangeNatIso t s b hb k H v E hE).hom.app x =
      (pullPlus (shriek k)).map ((lOR t s b k H v).inv.app (E.obj x)) ≫
        (oSA k).counit.app ((lerayShriekAb (v ≫ t) b).obj (E.obj x)) := by
    simp [lerayOpenExchangeNatIso, openShriekCounitNatIso]
  have hε : IsIso ((oSA k).counit.app ((lerayShriekAb (v ≫ t) b).obj (E.obj x))) := by
    have h0 : IsIso ((lerayOpenExchangeNatIso t s b hb k H v E hE).hom.app x) := inferInstance
    rw [hb'] at h0
    exact IsIso.of_isIso_comp_left ((pullPlus (shriek k)).map ((lOR t s b k H v).inv.app (E.obj x))) _
  have hinv : (lerayOpenExchangeNatIso t s b hb k H v E hE).inv.app x =
      inv ((oSA k).counit.app ((lerayShriekAb (v ≫ t) b).obj (E.obj x))) ≫
        (pullPlus (shriek k)).map ((lOR t s b k H v).hom.app (E.obj x)) := by
    rw [← cancel_epi ((lerayOpenExchangeNatIso t s b hb k H v E hE).hom.app x),
      Iso.hom_inv_id_app, hb', Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
      Iso.inv_hom_id_app]
    exact (CategoryTheory.Functor.map_id (pullPlus (shriek k)) _).symm
  have hη : (pullPlus (restr k)).map (inv ((oSA k).counit.app ((lerayShriekAb (v ≫ t) b).obj (E.obj x)))) =
      (oSA k).unit.app ((pullPlus (restr k)).obj ((lerayShriekAb (v ≫ t) b).obj (E.obj x))) := by
    rw [Functor.map_inv]
    exact IsIso.inv_eq_of_inv_hom_id ((oSA k).right_triangle_components _)
  have hn := (oSA k).unit.naturality ((lOR t s b k H v).hom.app (E.obj x))
  simp only [Functor.id_map, Functor.comp_map] at hn
  rw [hinv, Functor.map_comp, hη]
  exact hn.symm

end WeilConjectures.Etale
end

end
