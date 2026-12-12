-- Prove2me | solution 2 for AbelianRamsey.shift_bijection_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:21:26.725233+00:00
-- url     : https://prove2.me/submissions/23314fb3-aa8b-459f-9af4-cf0d749264d8

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (r : Nat) (hr : 2 ≤ r) (eps : Nat → Bool)
    (hinj : ∀ x y, x < r → y < r →
      (x + if eps x then 1 else 0) % r = (y + if eps y then 1 else 0) % r → x = y) :
    ∀ x y, x < r → y < r → eps x = eps y := by
  have hno_drop : ∀ z, z < r → eps z = true → eps ((z + 1) % r) = true := by
    intro z hzr hzt
    cases hnext : eps ((z + 1) % r)
    · exfalso
      have hlt : (z + 1) % r < r := Nat.mod_lt _ (by omega)
      have heq_mod : (z + if eps z then 1 else 0) % r =
          ((z + 1) % r + if eps ((z + 1) % r) then 1 else 0) % r := by
        rw [hzt, hnext]
        simp
      have hz_eq := hinj z ((z + 1) % r) hzr hlt heq_mod
      by_cases hlast : z + 1 < r
      · rw [Nat.mod_eq_of_lt hlast] at hz_eq; omega
      · have hz_eq_r : z + 1 = r := by omega
        rw [hz_eq_r, Nat.mod_self] at hz_eq; omega
    · rfl
  have hprop : ∀ z, z < r → eps z = true → ∀ k, eps ((z + k) % r) = true := by
    intro z hzr hzt k
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt hzr] using hzt
    | succ k ih =>
      have hstep := hno_drop ((z + k) % r) (Nat.mod_lt _ (by omega)) ih
      have hmod : ((z + k) % r + 1) % r = (z + (k + 1)) % r := by
        rw [← Nat.add_assoc, Nat.mod_add_mod]
      rwa [hmod] at hstep
  intro x y hxr hyr
  cases hx : eps x
  · cases hy : eps y
    · rfl
    · exfalso
      have h1 := hprop y hyr hy (r - y + x)
      have hmod : (y + (r - y + x)) % r = x := by
        have : y + (r - y + x) = r + x := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hxr]
      rw [hmod, hx] at h1
      cases h1
  · cases hy : eps y
    · exfalso
      have h1 := hprop x hxr hx (r - x + y)
      have hmod : (x + (r - x + y)) % r = y := by
        have : x + (r - x + y) = r + y := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hyr]
      rw [hmod, hy] at h1
      cases h1
    · rfl
