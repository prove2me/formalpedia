-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.constantLevelComplex_isLevel
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:09:56.711343+00:00
-- url     : https://prove2.me/submissions/e03533f7-3de6-4861-814b-1c1cddda5a9e

import Mathlib
import Definitions.hex_a6.hex_16.Def_WeilConjectures_PoincareDuality_TraceFKLerayConstantLevelData

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.constantLevelComplex_isLevel`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.shriekFiniteLimitsConstantLevel

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

set_option backward.isDefEq.respectTransparency.types false in

/-- The constant system is of finite level -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) :
    LerayLevelDiagram (constantLevelComplex ℓ X) := by
  intro ν
  let n := ℓ ^ (ν + 1)
  have hn : NeZero n := ⟨pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)⟩
  let G := constSheaf n X
  let L := (DerivedCategory.Plus.singleFunctor (Sheaves X n) 0).obj G
  let a := (exactPlusSingleNatIso (forgetFunctor X n) 0).app G
  let b := (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf X) 0).mapIso
    (levelC0 (X := X) n)
  exact ⟨n, hn, L, ⟨b.symm ≪≫ a.symm⟩⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end
