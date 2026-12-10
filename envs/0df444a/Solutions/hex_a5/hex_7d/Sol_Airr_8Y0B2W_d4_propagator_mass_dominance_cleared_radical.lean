-- Prove2me | solution 1 for Airr_8Y0B2W.d4_propagator_mass_dominance_cleared_radical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:25:49.568658+00:00
-- url     : https://prove2.me/submissions/4e9aaa04-4c4a-436e-ada6-432750645ca2

import Theorems.hex_c4.hex_20.Thm_Airr_8Y0B2W_add_mul_z
import Theorems.hex_b8.hex_8e.Thm_Airr_8Y0B2W_cleared_eq
import Theorems.hex_41.hex_99.Thm_Airr_8Y0B2W_lt_add_succ_pure

open Airr_8Y0B2W

theorem solution (p' q : Nat) :
    let p := p' + 1
    let m2_num := p * p
    let q2 := q * q
    let lhs := (16 * q2 + 2 * m2_num) * (16 * q2 + 2 * m2_num)
    let rhs := 256 * q2 * q2 + 64 * q2 * m2_num
    rhs < lhs := by
  dsimp only
  have h_eq := cleared_eq ((p' + 1) * (p' + 1)) (q * q)
  let a := p' * p' + p' + p'
  let k := 4 * (a * a + a + a) + 3
  have hsq : (p' + 1) * (p' + 1) = a + 1 := by
    dsimp only [a]
    rw [add_mul_z, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc]
  have ha : (a + 1) * (a + 1) = (a * a + a + a) + 1 := by
    rw [add_mul_z, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← Nat.add_assoc]
  have h4 : 4 * (((p' + 1) * (p' + 1)) * ((p' + 1) * (p' + 1))) = k + 1 := by
    dsimp only [k]
    rw [hsq, ha, Nat.mul_add, Nat.mul_one]
  have hsum :
      (256 * (q * q) * (q * q) + 64 * (q * q) * ((p' + 1) * (p' + 1)) + k) + 1 =
      (16 * (q * q) + 2 * ((p' + 1) * (p' + 1))) *
        (16 * (q * q) + 2 * ((p' + 1) * (p' + 1))) := by
    exact Eq.trans (by rw [h4, Nat.add_assoc]) h_eq
  exact @Eq.ndrec Nat _ (fun x => 256 * (q * q) * (q * q) + 64 * (q * q) * ((p' + 1) * (p' + 1)) < x)
    (lt_add_succ_pure (256 * (q * q) * (q * q) + 64 * (q * q) * ((p' + 1) * (p' + 1))) k) _ hsum
