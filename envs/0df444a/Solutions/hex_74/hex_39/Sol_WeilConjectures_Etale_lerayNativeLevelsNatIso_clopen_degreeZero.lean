-- Prove2me | solution 1 for WeilConjectures.Etale.lerayNativeLevelsNatIso_clopen_degreeZero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:54:40.132774+00:00
-- url     : https://prove2.me/submissions/a7e7ffc5-233e-4fb8-b9d6-e7b31ca05ebc

import Mathlib
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_d5.hex_84.Thm_WeilConjectures_Etale_lerayShriekCorner_clopen_degreeZero_diagram

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayNativeLevelsNatIso_clopen_degreeZero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The Leray composition isomorphism in degrees $(0,0)$ for finite models with open and closed sections -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] [IsClosedImmersion j] (p : P ⟶ S) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ S) [IsFinite q]
    (i : X ⟶ M) [IsOpenImmersion i] [IsClosedImmersion i] (r : M ⟶ Y) [IsFinite r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hrk : LocallyProjective K (r ≫ k)) (hp₀ : LocallyProjective K ((r ≫ k) ≫ q))
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (ℓ : ℕ) [Fact ℓ.Prime]
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ (0 : ℕ))
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ DerivedCategory.Plus.singleFunctor _ 0).obj x)).IsLE
      ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (lerayNativeLevelsNatIso w j p k q i r hp hq hr h 0 0 ℓ hd he hY hS).hom.app ν ≫
      (RfShriek.higher k q (2 * 0)).map
        ((openFiniteModelZeroIso i r (2 * 0) rfl).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (openFiniteModelZeroIso k q (2 * 0) rfl).hom.app ((smallEtalePushforward (i ≫ r)).obj ((CurveTr.Dsh ℓ X).obj ν)) =
    (openFiniteModelZeroIso j p (2 * (0 + 0)) rfl).hom.app ((CurveTr.Dsh ℓ X).obj ν) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj ((CurveTr.Dsh ℓ X).obj ν))
        (h.trans (Category.assoc (i ≫ r) k q))) ≫
      (smallEtalePushforwardComp (i ≫ r) (k ≫ q)).inv.app ((CurveTr.Dsh ℓ X).obj ν) := by
  rw [lerayNativeLevelsNatIso_eq_shriekCorner w j p k q i r hp hq hr h 0 0 ℓ hd he hY hS]
  exact lerayShriekCorner_clopen_degreeZero_diagram w j p k q i r hp hq hr hrk hp₀ h ℓ hd hS (CurveTr.Dsh ℓ X)
    (constantLevelComplex_isLevel ℓ X) (fun x a => constantLevelShriek_isPrimary ℓ i r x a) ν

end WeilConjectures.Etale
end

end
