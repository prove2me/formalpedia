-- Prove2me | solution 1 for GlobalTheory.RealMult.LevelPow.dvd_of_mul_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:24.929925+00:00
-- url     : https://prove2.me/submissions/351f9d59-ce1c-4c7f-995f-4b65ce7ce962

import Mathlib.NumberTheory.NumberField.Basic
set_option autoImplicit false
open NumberField
variable {F : Type} [Field F] [NumberField F]

theorem solution {M M' : ℕ} (hM' : M' ≠ 0) {a : 𝓞 F}
    (h : ((M * M' : ℕ) : 𝓞 F) ∣ (M' : 𝓞 F) * a) : (M : 𝓞 F) ∣ a := by
  have hn : (M' : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hM'
  rwa [Nat.cast_mul, mul_comm (M : 𝓞 F), mul_dvd_mul_iff_left hn] at h
