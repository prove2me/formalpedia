-- Prove2me | solution 1 for DegenerateFlexibleColoring.T19_base_step_property4_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:50:47.37392+00:00
-- url     : https://prove2.me/submissions/9df0e284-d09a-4203-a6e3-8a6e4424f30f

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d k M : Nat) (hd : 1 ≤ d) (hk : d + M ≤ k) :
    M * d ≤ (d + 1) * (k - 1) := by
  have h1 : M ≤ k - 1 := by omega
  have h2 : d ≤ d + 1 := Nat.le_succ d
  have h3 : M * d ≤ (k - 1) * (d + 1) := Nat.mul_le_mul h1 h2
  rw [Nat.mul_comm (k - 1) (d + 1)] at h3
  exact h3
