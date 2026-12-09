-- Prove2me | solution 2 for SignlessLaplacianCore.four_dvd_of_odd_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:18:31.109263+00:00
-- url     : https://prove2.me/submissions/c692700d-b1c7-45f0-91f3-fbe8f402da05

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (a b : Nat) (hodd : a % 2 = 1) (h4 : 4 ∣ a * b) :
    4 ∣ b := by
  have h2 : Nat.Coprime 2 a := by
    rw [Nat.Coprime, Nat.gcd_rec 2 a]
    have hmod : a % 2 = 1 := hodd
    rw [hmod]
    decide
  have h4eq : 4 = 2 * 2 := rfl
  have hcop : Nat.Coprime 4 a := by
    rw [h4eq]
    exact h2.mul_left h2
  exact hcop.dvd_of_dvd_mul_left h4
