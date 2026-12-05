-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentHigher_self
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T02:58:30.88536+00:00
-- url     : https://prove2.me/submissions/7ebba916-677b-4db4-9dfb-ceff03faaf7f

import Mathlib
import Definitions.hex_f5.hex_e3.Def_WeilConjectures_Etale_ShriekHigherOHeavy
import Theorems.hex_60.hex_14.Thm_WeilConjectures_Etale_lerayIndependentNatIso_self

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentHigher_self`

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
open WeilConjectures.PoincareDuality.TraceFK (LerayLevelDiagram)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The change-of-model isomorphism of a model with itself is the identity -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    [LocallyOfFiniteType (p ≫ w)] [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (h : j ≫ p = j ≫ p) {D : Type} [Category D]
    (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0)) (n : ℕ) :
    lerayIndependentHigher w j p j p hp hp h G hG n = Iso.refl _ := by
  have e : lerayIndependentO w j p j p hp hp h _ hG = Iso.refl _ := by
    rw [lerayIndependentO_def]
    exact lerayIndependentNatIso_self w j p hp h _ hG
  unfold lerayIndependentHigher
  rw [e]
  ext x
  simp

end WeilConjectures.Etale
end

end
