-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.normalized_baseChange_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:16.266283+00:00
-- url     : https://prove2.me/submissions/f49d3342-88c7-4293-a12b-78d079ec862c

import Mathlib
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.normalized_baseChange_of_eq`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace WeilConjectures.PoincareDuality.TraceFK

section Generic

variable {C D : Type*} [Category C] [Category D]

/-- A diagram chase: trace of the output, then gluing of the input -/
theorem _root_.solution (V : C ⥤ D) {X₀ X₁ X₂ : C} (x : X₀ ⟶ X₁) (τ : X₁ ⟶ X₂)
    {T W₀ W₀' W₁ W₁' W₂ : D} (c₀ : V.obj X₂ ⟶ T)
    (β₁ β₁' : V.obj X₁ ⟶ W₁) (m₁ : W₁ ⟶ W₁') (m₂ : W₁' ⟶ W₂) (τ' : W₂ ⟶ T)
    (β₀ β₀' : V.obj X₀ ⟶ W₀) (n₁ : W₀ ⟶ W₀') (n₂ : W₀' ⟶ W₂)
    (h_out : V.map τ ≫ c₀ = β₁ ≫ m₁ ≫ m₂ ≫ τ')
    (h_in : V.map x ≫ β₁' ≫ m₁ ≫ m₂ = β₀' ≫ n₁ ≫ n₂)
    (hβ₁ : β₁' = β₁) (hβ₀ : β₀' = β₀) :
    V.map (x ≫ τ) ≫ c₀ = β₀ ≫ n₁ ≫ n₂ ≫ τ' := by
  subst hβ₁ hβ₀
  have h := congrArg (· ≫ τ') h_in
  simp only [Category.assoc] at h
  rw [Functor.map_comp, Category.assoc, h_out]
  exact h

end Generic

set_option backward.isDefEq.respectTransparency false

end WeilConjectures.PoincareDuality.TraceFK
end

end
