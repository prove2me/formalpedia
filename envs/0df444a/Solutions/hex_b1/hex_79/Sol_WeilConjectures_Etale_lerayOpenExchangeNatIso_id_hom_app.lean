-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenExchangeNatIso_id_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:33.247149+00:00
-- url     : https://prove2.me/submissions/fd798cc4-e9ff-4edd-809f-0c0f15645105

import Mathlib
import Definitions.hex_bd.hex_31.Def_WeilConjectures_Etale_DominatedInnerIsoRestrDefs
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy

attribute [local instance] WeilConjectures.Etale.sq1bShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenExchangeNatIso_id_hom_app`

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

variable {K : Type} [Field K] [PerfectField K] {X P T : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
  (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

/-- Components of the open exchange for an identity open part -/
theorem _root_.solution (x : D) :
    (lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E hE).hom.app x =
      (pullPlus (shriek j)).map ((lOR u (𝟙 X) a j H (𝟙 X)).inv.app (E.obj x)) ≫
        (oSA j).counit.app ((lerayShriekAb ((𝟙 X) ≫ u) a).obj (E.obj x)) := by
  simp [lerayOpenExchangeNatIso, openShriekCounitNatIso]

end WeilConjectures.Etale
end

end
