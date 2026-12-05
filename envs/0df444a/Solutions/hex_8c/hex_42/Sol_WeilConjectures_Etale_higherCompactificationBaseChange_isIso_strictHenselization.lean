-- Prove2me | solution 1 for WeilConjectures.Etale.higherCompactificationBaseChange_isIso_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:49:20.294184+00:00
-- url     : https://prove2.me/submissions/2ddfc889-a482-4de7-9168-2e58a6a9a63b

import Mathlib
import Theorems.hex_e7.hex_3e.Thm_WeilConjectures_Etale_higherCompactificationBaseChange_isIso_iff
import Theorems.hex_99.hex_af.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_isIso_psi
import Theorems.hex_09.hex_18.Thm_WeilConjectures_Etale_isIso_psi_tc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higherCompactificationBaseChange_isIso_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

open WeilConjectures WeilConjectures.Etale in

/-- $R^qf_!$ commutes with base change to a strict henselization -/
theorem _root_.solution
    {V : Scheme.{u}} [IsAffine V] {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
    (v : Spec (.of Ω₀) ⟶ V) {U P Pprime : Scheme.{u}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ V) [IsProper p] (gprime : Pprime ⟶ P) (pprime : Pprime ⟶ Spec (OSh v))
    (h : IsPullback gprime pprime p (tc v)) (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    IsIso (WeilConjectures.Etale.higherCompactificationBaseChange j p (tc v) gprime pprime h q F) := by
  rw [WeilConjectures.Etale.higherCompactificationBaseChange_isIso_iff]
  have : QuasiCompact pprime := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  have : QuasiSeparated pprime := MorphismProperty.of_isPullback (P := @QuasiSeparated) h inferInstance
  exact WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_isIso_psi h
    (fun Ω _ _ s' ↦ WeilConjectures.Etale.isIso_psi_tc v s') q _
end

end
