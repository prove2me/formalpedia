-- Prove2me | solution 1 for WeilConjectures.Etale.exists_eq_of_isIntegral_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:39.991173+00:00
-- url     : https://prove2.me/submissions/85c1d2b4-bb9b-4dcd-ad70-cb08669c31f2

import Mathlib
import Theorems.hex_28.hex_05.Thm_WeilConjectures_Etale_eq_of_mul_unit_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_eq_of_isIntegral_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Integral closure is preserved by localization of the base -/
theorem _root_.solution
    {B F BS FS : Type*} [CommRing B] [CommRing F] [CommRing BS] [CommRing FS]
    [Algebra B F] [Algebra B BS] [Algebra B FS] [Algebra F FS] [Algebra BS FS]
    [IsScalarTower B F FS] [IsScalarTower B BS FS]
    (S : Submonoid B) [IsLocalization S BS] [IsLocalization (Algebra.algebraMapSubmonoid F S) FS]
    (hB : ∀ f : F, IsIntegral B f → ∃ b : B, algebraMap B F b = f)
    (x : FS) (hx : IsIntegral BS x) : ∃ y : BS, algebraMap BS FS y = x := by
  obtain ⟨⟨s, hs⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization S (Rₘ := BS) x hx
  obtain ⟨⟨f, ⟨t, t0, ht0, rfl⟩⟩, hft⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid F S)
    ((s : B) • x)
  simp only at hft
  have ht : algebraMap F FS (algebraMap B F t0) = algebraMap B FS t0 :=
    (IsScalarTower.algebraMap_apply B F FS t0).symm
  have hf : IsIntegral B (algebraMap F FS f) := by
    rw [← hft, ht]; exact hsx.mul isIntegral_algebraMap
  obtain ⟨u, hu, hfu⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map S (Sₘ := FS) hf
  obtain ⟨b, hb⟩ := hB _ hfu
  have hm : s * t0 * u ∈ S := S.mul_mem (S.mul_mem hs ht0) hu
  refine ⟨IsLocalization.mk' BS b ⟨s * t0 * u, hm⟩, ?_⟩
  have hunit : IsUnit (algebraMap B FS (s * t0 * u)) := by
    rw [IsScalarTower.algebraMap_apply B BS FS]
    exact (IsLocalization.map_units BS ⟨s * t0 * u, hm⟩).map _
  refine eq_of_mul_unit_eq hunit (b := algebraMap B FS b) ?_ ?_
  · rw [IsScalarTower.algebraMap_apply B BS FS (s * t0 * u), ← map_mul,
      IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
  · have e1 : algebraMap B FS b = algebraMap B FS u * algebraMap F FS f := by
      rw [IsScalarTower.algebraMap_apply B F FS b, hb, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply]
    rw [e1, ← hft, ht, Algebra.smul_def, map_mul, map_mul]
    ring

end WeilConjectures.Etale

end
