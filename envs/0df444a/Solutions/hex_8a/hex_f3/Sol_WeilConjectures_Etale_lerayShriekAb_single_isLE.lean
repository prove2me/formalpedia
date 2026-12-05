-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekAb_single_isLE
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:25.727034+00:00
-- url     : https://prove2.me/submissions/2b4d3313-280a-4561-a037-fe636692db27

import Mathlib
import Definitions.hex_1f.hex_a7.Def_WeilConjectures_Etale_LerayShriekAbSingleIsLEDefs

attribute [local instance] WeilConjectures.Etale.tbShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekAb_single_isLE`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus rfShift)

open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Boundedness of $R(i,r)_!$ on a sheaf placed in any degree -/
theorem _root_.solution {X P S : Scheme.{0}} (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ S)
    (W : SmallEtaleAbelianSheaf X) (h0 : ((lerayShriekAb i r).obj ((Sp _ 0).obj W)).IsLE 0) (a : ℕ) :
    ((lerayShriekAb i r).obj ((Sp _ (a : ℤ)).obj W)).IsLE (a : ℤ) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ShiftStep (lerayShriekAb i r), IsIso σ :=
    ⟨(ShiftStep.ofCommShift (pullPlus (shriek i))).comp (rfShift (smallEtalePushforward r)),
      ShiftStep.isIso_comp _ _⟩
  induction a with
  | zero => simpa using h0
  | succ a ih =>
    have e : (lerayShriekAb i r).obj ((Sp _ (a : ℤ)).obj W) ≅
        ((lerayShriekAb i r).obj ((Sp _ ((a + 1 : ℕ) : ℤ)).obj W))⟦(1 : ℤ)⟧ :=
      (lerayShriekAb i r).mapIso (((DerivedCategory.Plus.singleFunctors _).shiftIso 1 (a : ℤ) ((a + 1 : ℕ) : ℤ)
        (by push_cast; ring)).app W).symm ≪≫ asIso (σ.app _)
    haveI := ih
    haveI : (((lerayShriekAb i r).obj ((Sp _ ((a + 1 : ℕ) : ℤ)).obj W))⟦(1 : ℤ)⟧).IsLE (a : ℤ) :=
      DerivedCategory.Plus.TStructure.t.isLE_of_iso e (a : ℤ)
    exact DerivedCategory.Plus.TStructure.t.isLE_of_shift _ ((a + 1 : ℕ) : ℤ) 1 (a : ℤ) (by push_cast; ring)

end WeilConjectures.Etale
end

end
