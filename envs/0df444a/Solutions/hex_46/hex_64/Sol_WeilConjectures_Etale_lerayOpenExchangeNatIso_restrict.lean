-- Prove2me | solution 1 for WeilConjectures.Etale.lerayOpenExchangeNatIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:40.243319+00:00
-- url     : https://prove2.me/submissions/5c98462e-3b40-42c5-abbf-e6db138c19a3

import Mathlib
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayOpenExchangeNatIso_restrict`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayOpenExchangeNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The open–proper exchange isomorphism is compatible with reindexing the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {U P X V Y : Scheme.{0}} (jP : P ⟶ X) [IsOpenImmersion jP]
    (r : P ⟶ V) (g : X ⟶ Y) [IsProper g] (hg : LocallyProjective K g)
    (jV : V ⟶ Y) [IsOpenImmersion jV] (H : IsPullback jP r g jV)
    (j : U ⟶ P) [IsOpenImmersion j] {D D' : Type*} [Category* D] [Category* D'] (F : D' ⥤ D)
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf U)) (hE : LerayLevelDiagram E)
    (hFE : LerayLevelDiagram (F ⋙ E)) :
    lerayOpenExchangeNatIso jP r g hg jV H j (F ⋙ E) hFE =
      Functor.isoWhiskerLeft F (lerayOpenExchangeNatIso jP r g hg jV H j E hE) :=
  Iso.ext (NatTrans.ext (funext fun _ ↦ rfl))

end WeilConjectures.Etale
end

end
