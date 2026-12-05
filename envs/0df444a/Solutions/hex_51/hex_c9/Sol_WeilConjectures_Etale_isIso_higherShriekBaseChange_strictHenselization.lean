-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherShriekBaseChange_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:30:08.571541+00:00
-- url     : https://prove2.me/submissions/e3f73e0b-21bd-4b4f-80a5-190a897839e6

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Theorems.hex_8c.hex_42.Thm_WeilConjectures_Etale_higherCompactificationBaseChange_isIso_strictHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherShriekBaseChange_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

namespace WeilConjectures.Etale

/-- Base change to the strict henselization for a proper model -/
theorem _root_.solution {V : Scheme.{u}} [IsAffine V]
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (v : Spec (.of Ω₀) ⟶ V) {U P U' P' : Scheme.{u}}
    (j : U ⟶ P) (p : P ⟶ V) (j' : U' ⟶ P') (p' : P' ⟶ Spec (OSh v)) [IsOpenImmersion j]
    [IsOpenImmersion j'] [IsProper p] {i : P' ⟶ P} {u : U' ⟶ U}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p (tc v)) (q : ℕ) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by
  have h : ∀ F, IsIso ((higherShriekBaseChange j p j' p' hJ hP q).app F) := fun F ↦ by
    rw [higherShriekBaseChange_app]
    have := higherCompactificationBaseChange_isIso_strictHenselization v j p i p' hP q F
    have : IsIso (higherDirectImageBaseChange hP q ((shriek j).obj F)) := this
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end WeilConjectures.Etale
end

end
