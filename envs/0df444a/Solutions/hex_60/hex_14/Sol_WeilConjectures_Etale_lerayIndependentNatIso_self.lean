-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_self
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:13.552415+00:00
-- url     : https://prove2.me/submissions/adcab6cb-1cd0-41c0-9410-6163ae3240ba

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Theorems.hex_62.hex_a6.Thm_WeilConjectures_Etale_lerayCompactificationGraph_self_a_eq_b

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_self`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem dom_cancel {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a b : T ⟶ P) [IsProper a] [IsProper b]
    (ha : LocallyProjective K a) (hb : LocallyProjective K b) (u : X ⟶ T) [IsOpenImmersion u]
    (Ha : IsPullback u (𝟙 X) a j) (Hb : IsPullback u (𝟙 X) b j) (hab : a = b)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E)
    (hG : E ⋙ lerayShriekAb u (a ≫ p) = E ⋙ lerayShriekAb u (b ≫ p)) :
    (lerayDominatedNatIso j p a ha u Ha E hE).symm ≪≫ eqToIso hG ≪≫
      lerayDominatedNatIso j p b hb u Hb E hE = Iso.refl _ := by
  subst hab
  ext1
  simp

/-- The model-independence isomorphism of a model with itself is the identity -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    [LocallyOfFiniteType (p ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (h : j ≫ p = j ≫ p) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayIndependentNatIso w j p j p hp hp h E hE = Iso.refl _ := by
  unfold lerayIndependentNatIso
  exact dom_cancel j p _ _ _ _ _ _ _ (lerayCompactificationGraph_self_a_eq_b w j p hp _) E hE _

end WeilConjectures.Etale
end

end
