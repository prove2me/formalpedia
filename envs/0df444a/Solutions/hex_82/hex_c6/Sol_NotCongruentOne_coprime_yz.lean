-- Prove2me | solution 1 for NotCongruentOne.coprime_yz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:04:27.272443+00:00
-- url     : https://prove2.me/submissions/3d575e72-c4c5-427b-864c-77fd5d3e197e

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
import Theorems.hex_e8.hex_23.Thm_NotCongruentOne_coprime_xy

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution {x y z : ℤ} (h : Minimal x y z) : Int.gcd y z = 1 := by
  by_contra hyz
  obtain ⟨p, hp, hpy, hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hyz
  have hpy' : (p : ℤ) ∣ y := Int.natCast_dvd.mpr hpy
  have hpz' : (p : ℤ) ∣ z := Int.natCast_dvd.mpr hpz
  have hpx4 : (p : ℤ) ∣ x ^ 4 := by
    have : x ^ 4 = y ^ 4 + z ^ 2 := by linear_combination h.1.2.2
    rw [this]
    exact dvd_add (dvd_pow hpy' (by norm_num)) (dvd_pow hpz' (by norm_num))
  have hpx : (p : ℤ) ∣ x := Int.Prime.dvd_pow' hp hpx4
  have h1 : (p : ℤ) ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hpx hpy'
  rw [coprime_xy h] at h1
  have := Int.eq_one_of_dvd_one (by positivity) h1
  exact hp.one_lt.ne' (by exact_mod_cast this)
end NotCongruentOne
