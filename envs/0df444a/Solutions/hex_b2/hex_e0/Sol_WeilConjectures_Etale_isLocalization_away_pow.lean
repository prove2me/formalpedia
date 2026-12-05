-- Prove2me | solution 1 for WeilConjectures.Etale.isLocalization_away_pow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:53.496835+00:00
-- url     : https://prove2.me/submissions/225e16a0-db55-4f2c-acf1-c516ee9f43a4

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isLocalization_away_pow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Localizing at a power -/
theorem _root_.solution {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (t : R)
    (n : ℕ) (hn : 0 < n) [IsLocalization.Away t T] : IsLocalization.Away (t ^ n) T := by
  refine ⟨?_, fun z => ?_, fun {x y} h => ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := T) t).pow n).pow k
  · obtain ⟨⟨y, _, k, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers t) z
    refine ⟨⟨y * t ^ ((n - 1) * k), ⟨(t ^ n) ^ k, k, rfl⟩⟩, ?_⟩
    simp only at hz ⊢
    have hk : (t ^ n) ^ k = t ^ k * t ^ ((n - 1) * k) := by
      rw [← pow_mul, ← pow_add]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [hk, map_mul, map_mul, ← mul_assoc, hz]
  · obtain ⟨⟨_, k, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers t) T).1 h
    refine ⟨⟨(t ^ n) ^ k, k, rfl⟩, ?_⟩
    simp only at hc ⊢
    have hk : (t ^ n) ^ k = t ^ ((n - 1) * k) * t ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [hk, mul_assoc, mul_assoc, hc]

end WeilConjectures.Etale

end
