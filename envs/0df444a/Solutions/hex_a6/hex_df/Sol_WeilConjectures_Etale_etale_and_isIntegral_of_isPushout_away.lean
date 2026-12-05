-- Prove2me | solution 1 for WeilConjectures.Etale.etale_and_isIntegral_of_isPushout_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:29.612087+00:00
-- url     : https://prove2.me/submissions/e9a7d4f1-9464-4cd3-a6c9-bb90b13dc6a5

import Mathlib
import Theorems.hex_ab.hex_93.Thm_WeilConjectures_Etale_etale_of_isPushout
import Theorems.hex_b2.hex_e0.Thm_WeilConjectures_Etale_isLocalization_away_pow

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etale_and_isIntegral_of_isPushout_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Base change of an integral étale algebra along a root of the inverted element -/
theorem _root_.solution
    {R Rπ R₁ Rf E E₁ : Type*} [CommRing R] [CommRing Rπ] [CommRing R₁] [CommRing Rf] [CommRing E]
    [CommRing E₁] (π : R) (t : R₁) (n : ℕ) (hn : 0 < n)
    [Algebra R Rπ] [IsLocalization.Away π Rπ] [Algebra R R₁] (hπt : algebraMap R R₁ π = t ^ n)
    [Algebra R₁ Rf] [IsLocalization.Away t Rf] [Algebra R Rf] [IsScalarTower R R₁ Rf]
    [Algebra Rπ Rf] [IsScalarTower R Rπ Rf]
    [Algebra R E] [Algebra Rπ E] [IsScalarTower R Rπ E] [Algebra.Etale Rπ E]
    [Algebra.IsIntegral Rπ E]
    [Algebra R E₁] [Algebra R₁ E₁] [Algebra E E₁] [Algebra Rπ E₁] [Algebra Rf E₁]
    [IsScalarTower R E E₁] [IsScalarTower Rπ E E₁] [IsScalarTower Rπ Rf E₁] [IsScalarTower R R₁ E₁]
    [IsScalarTower R Rf E₁] [IsScalarTower R₁ Rf E₁] [Algebra.IsPushout R E R₁ E₁] :
    Algebra.Etale Rf E₁ ∧ Algebra.IsIntegral Rf E₁ := by
  have hM : Algebra.algebraMapSubmonoid R₁ (Submonoid.powers π) = Submonoid.powers (t ^ n) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, hπt]
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid R₁ (Submonoid.powers π)) Rf := by
    rw [hM]; exact isLocalization_away_pow t n hn
  have h0 : Algebra.IsPushout R Rπ R₁ Rf :=
    ((Algebra.isLocalization_iff_isPushout (Submonoid.powers π) Rπ (T := R₁) (B := Rf)).1
      hloc).symm
  have h1 : Algebra.IsPushout Rπ E Rf E₁ :=
    (Algebra.IsPushout.comp_iff R Rπ R₁ (T := E) (S' := Rf) (T' := E₁)).1 inferInstance
  have h2 : Algebra.IsPushout Rπ Rf E E₁ := h1.symm
  exact ⟨etale_of_isPushout (R := Rπ) (S := Rf) (R' := E) (S' := E₁),
    Algebra.IsPushout.isIntegral (R := Rπ) (S := E) (A := Rf) (SA := E₁)⟩

end WeilConjectures.Etale

end
