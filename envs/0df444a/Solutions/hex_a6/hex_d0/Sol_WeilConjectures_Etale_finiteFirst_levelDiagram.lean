-- Prove2me | solution 1 for WeilConjectures.Etale.finiteFirst_levelDiagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:37.89332+00:00
-- url     : https://prove2.me/submissions/2963bb49-4184-46f7-8f61-6e5012486b57

import Mathlib
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_2a.hex_66.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single
import Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek
import Theorems.hex_0f.hex_09.Thm_WeilConjectures_Etale_lerayLevelDiagram_of_iso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteFirst_levelDiagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The degree-zero compactly supported images of the constant levels form a Leray level diagram -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U M T : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (r : M ⟶ T) :
    LerayLevelDiagram ((CurveTr.Dsh ℓ U ⋙ RfShriek.higher i r (2 * 0)) ⋙ Sp (SmallEtaleAbelianSheaf T) 0) := by
  have h := lerayLevelDiagram_comp_homology_single _
    (lerayLevelDiagram_comp_shriek i r _ (constantLevelComplex_isLevel ℓ U)) ((0 : ℕ) : ℤ)
  exact lerayLevelDiagram_of_iso
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (CurveTr.Dsh ℓ U) (shriekHigherNatIso i r 0))
      (Sp (SmallEtaleAbelianSheaf T) 0)) h

end WeilConjectures.Etale
end

end
