-- Prove2me | solution 1 for ModPHammingCapacity.antipodal_complement_invariance_mod_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:18:30.466571+00:00
-- url     : https://prove2.me/submissions/005d83ae-cf37-4f00-b4e0-488a12375dcb

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_25.hex_1c.Thm_ModPHammingCapacity_complement_sq_mod_p
import Theorems.hex_28.hex_c3.Thm_ModPHammingCapacity_hamDistVec_compl_add
import Theorems.hex_8a.hex_2c.Thm_ModPHammingCapacity_pow_even_mod_eq

open ModPHammingCapacity

theorem solution (n p : Nat) (hp_odd : p % 2 = 1) (hpn : n % p = 0)
    (x y : Fin n → Bool) :
    (hamDistVec (bitComplVec x) y) ^ (p - 1) % p = (hamDistVec x y) ^ (p - 1) % p := by
  have hsum := hamDistVec_compl_add x y
  have hcomp : hamDistVec (bitComplVec x) y = n - hamDistVec x y := by omega
  have hle : hamDistVec x y ≤ n := by omega
  rw [hcomp]
  have hsq := complement_sq_mod_p p n (hamDistVec x y) hpn hle
  have heven : p - 1 = 2 * ((p - 1) / 2) := by omega
  rw [heven]
  exact pow_even_mod_eq p (n - hamDistVec x y) (hamDistVec x y) hsq ((p - 1) / 2)
