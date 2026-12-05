-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherShriekBaseChange_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:33.800315+00:00
-- url     : https://prove2.me/submissions/945345da-ad01-422a-854b-b442a8476ece

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_4a.hex_dc.Def_WeilConjectures_Etale_BaseChangeEtaleHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherShriekBaseChange_of_etale`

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

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

/-- Étale base change for compactly supported direct images -/
theorem _root_.solution {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P)
    (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j']
    [QuasiCompact p] [QuasiSeparated p] [QuasiCompact p'] [QuasiSeparated p']
    {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y} [Etale v]
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by
  have h : ∀ F, IsIso ((higherShriekBaseChange j p j' p' hJ hP q).app F) := fun F ↦ by
    rw [higherShriekBaseChange_app]
    have := WeilConjectures.Etale.ShStalk.isIso_higherDirectImageBaseChange_of_etale hP q
      ((WeilConjectures.Etale.shriek j).obj F)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end WeilConjectures.Etale
end

end
