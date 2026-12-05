-- Prove2me | solution 1 for WeilConjectures.Etale.exists_eq_of_isIntegral_away
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:37.917152+00:00
-- url     : https://prove2.me/submissions/7b27dc1e-64c7-4528-80da-d4e0ee8aa286

import Mathlib
import Theorems.hex_6b.hex_50.Thm_WeilConjectures_Etale_mem_span_of_isIntegral_mul_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_eq_of_isIntegral_away`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

/-- Integral elements of a localization of a flat normal algebra -/
theorem _root_.solution {R S T : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] [Module.Flat R S]
    (hnorm : ∀ (Q : Ideal S) [Q.IsMaximal],
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (p : R) (hp0 : p ≠ 0) (q : S) (hq : algebraMap R S p = q)
    [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [IsLocalization.Away q T]
    (x : T) (hx : IsIntegral R x) : ∃ s : S, algebraMap S T s = x := by
  obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers q) x
  obtain ⟨k, hk⟩ := m.2
  have hM : Submonoid.powers p ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hp0
  have hsub : Algebra.algebraMapSubmonoid S (Submonoid.powers p) = Submonoid.powers q := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers, hq]
  have : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers p)) T := by
    rw [hsub]; infer_instance
  have hpk : algebraMap R S (p ^ k) = (m : S) := by rw [map_pow, hq, ← hk]
  have hmul : IsLocalization.mk' T s m * algebraMap R T (p ^ k) = algebraMap S T s := by
    rw [IsScalarTower.algebraMap_apply R S T, hpk]
    exact IsLocalization.mk'_spec T s m
  have hmem := mem_span_of_isIntegral_mul_eq hnorm (p ^ k) s (Submonoid.powers p) hM _ hmul hx
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨t, ?_⟩
  have hu : IsUnit (algebraMap R T (p ^ k)) := by
    rw [IsScalarTower.algebraMap_apply R S T, hpk]
    exact IsLocalization.map_units T m
  refine (hu.mul_left_inj).1 ?_
  rw [hmul, ← ht, map_mul, ← IsScalarTower.algebraMap_apply]

end WeilConjectures.Etale

end
