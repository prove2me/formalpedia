-- Prove2me | solution 1 for Immanant3CycleRG.staircase_c_cm1_div_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:57:23.453029+00:00
-- url     : https://prove2.me/submissions/db40e981-ce3b-48ad-9bd7-0d1c5d3c2a87

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5
import Theorems.hex_94.hex_12.Thm_Immanant3CycleRG_two_mul_tri

open Immanant3CycleRG

theorem solution (r : Nat) :
    3 ∣ (tri r * (tri r - 1)) := by
  have hmod : tri r % 3 = 0 ∨ tri r % 3 = 1 ∨ tri r % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h0) _
  · have hm : (tri r - 1) % 3 = 0 := by omega
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hm) _
  · have ht := two_mul_tri r
    have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    exfalso
    rcases hr3 with a | a | a
    · have h1 : (r + 1) % 3 = 1 := by omega
      have hprod : (r * (r + 1)) % 3 = 0 := by rw [Nat.mul_mod, a, h1]
      omega
    · have h1 : (r + 1) % 3 = 2 := by omega
      have hprod : (r * (r + 1)) % 3 = 2 := by rw [Nat.mul_mod, a, h1]
      omega
    · have h1 : (r + 1) % 3 = 0 := by omega
      have hprod : (r * (r + 1)) % 3 = 0 := by rw [Nat.mul_mod, a, h1]
      omega
