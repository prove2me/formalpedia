-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:28.27536+00:00
-- url     : https://prove2.me/submissions/f98e3659-6e4a-478b-a54d-3385542f1fd1

import Mathlib
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_0b.hex_71.Thm_WeilConjectures_PoincareDuality_TraceFK_constantFiniteShriek_isLE

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.constantFiniteLerayInput_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesFiniteLimitsShriekFiniteLerayTruncationZero WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isLE WeilConjectures.PoincareDuality.TraceFK.finiteShriek_isGE WeilConjectures.PoincareDuality.TraceFK.finiteLerayInput_isLE WeilConjectures.PoincareDuality.TraceFK.finiteLerayInput_isGE WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isLE WeilConjectures.PoincareDuality.TraceFK.constantFiniteShriek_isGE

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Constant finite Leray inputs are bounded above -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {U M Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] :
    ∀ ν : ℕ, ((constantLevelComplex ℓ U ⋙ lerayShriekAb i r ⋙
      pullPlus (shriek k)).obj ν).IsLE 0 :=
  fun ν => finiteLerayInput_isLE i r k ((CurveTr.Dsh ℓ U).obj ν)

end WeilConjectures.PoincareDuality.TraceFK
end

end
