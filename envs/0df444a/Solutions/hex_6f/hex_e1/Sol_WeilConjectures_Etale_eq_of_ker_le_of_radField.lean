-- Prove2me | solution 1 for WeilConjectures.Etale.eq_of_ker_le_of_radField
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:23.86082+00:00
-- url     : https://prove2.me/submissions/c20db384-7c13-4c70-b3d9-872c9124397e

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Theorems.hex_0b.hex_5f.Thm_WeilConjectures_Etale_mem_radField_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.eq_of_ker_le_of_radField`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RadField

variable {R : Type*} [CommRing R] {Ω : Type v} [Field Ω]

/-- Ring maps to a field agreeing on a subring and radicial over it are equal -/
theorem _root_.solution {S : Type*} [CommRing S] (j : R →+* S) (μ μ' : S →+* Ω)
    (hμ : μ.comp j = μ'.comp j) (hker : RingHom.ker μ ≤ RingHom.ker μ')
    (hrad : ∀ s, μ s ∈ radField (μ.comp j)) : μ = μ' := by
  ext s
  obtain ⟨n, hn⟩ := (mem_radField_iff _ _).1 (hrad s)
  set q := ringExpChar Ω
  obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 hn
  rw [← RingHom.coe_range, Subring.closure_eq] at hy hz
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  have hq0 : q ^ n ≠ 0 := pow_ne_zero _ (expChar_pos Ω q).ne'
  by_cases hb : (μ.comp j) b = 0
  · have h0 : μ s ^ q ^ n = 0 := by rw [← hyz, hb, div_zero]
    have hs : μ s = 0 := (pow_eq_zero_iff hq0).1 h0
    have : μ' s = 0 := hker hs
    rw [hs, this]
  · have hrel : μ (s ^ q ^ n * j b - j a) = 0 := by
      rw [map_sub, map_mul, map_pow]
      change μ s ^ q ^ n * (μ.comp j) b - (μ.comp j) a = 0
      rw [← hyz, div_mul_cancel₀ _ hb, sub_self]
    have h' : μ' (s ^ q ^ n * j b - j a) = 0 := hker hrel
    rw [map_sub, map_mul, map_pow, sub_eq_zero] at h'
    have hb' : μ' (j b) ≠ 0 := by
      rw [← RingHom.comp_apply, ← hμ]
      exact hb
    have ha' : μ' (j a) = (μ.comp j) a := by rw [hμ]; rfl
    have hb'' : μ' (j b) = (μ.comp j) b := by rw [hμ]; rfl
    have : μ' s ^ q ^ n = μ s ^ q ^ n := by
      rw [← hyz, eq_div_iff hb, ← hb'', h', ha']
    exact iterateFrobenius_inj Ω q n (by simpa [iterateFrobenius_def] using this.symm)

end RadField

end WeilConjectures.Etale

end
