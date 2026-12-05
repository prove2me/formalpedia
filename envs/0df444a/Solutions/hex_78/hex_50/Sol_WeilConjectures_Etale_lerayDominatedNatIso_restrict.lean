-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_restrict
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:11.043471+00:00
-- url     : https://prove2.me/submissions/564993dc-9bb1-47d2-820b-009dc3e6402b

import Mathlib
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
import Theorems.hex_46.hex_64.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_restrict`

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
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram lerayDominatedNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The dominated comparison is compatible with reindexing the diagram -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D D' : Type*} [Category* D] [Category* D'] (F : D' ⥤ D)
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E)
    (hFE : LerayLevelDiagram (F ⋙ E)) :
    lerayDominatedNatIso j p a ha u H (F ⋙ E) hFE =
      Functor.isoWhiskerLeft F (lerayDominatedNatIso j p a ha u H E hE) := by
  unfold lerayDominatedNatIso
  rw [lerayOpenExchangeNatIso_restrict u (𝟙 X) a ha j H (𝟙 X) F E hE hFE]
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp

end WeilConjectures.Etale
end

end
