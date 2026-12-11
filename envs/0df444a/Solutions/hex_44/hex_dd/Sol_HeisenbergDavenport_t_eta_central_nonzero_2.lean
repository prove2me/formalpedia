-- Prove2me | solution 2 for HeisenbergDavenport.t_eta_central_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:10:24.321722+00:00
-- url     : https://prove2.me/submissions/474c7344-6789-4733-92b1-c2465dfde7f8

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
import Theorems.hex_eb.hex_b4.Thm_HeisenbergDavenport_nat_mod_zero_ge
import Theorems.hex_a1.hex_da.Thm_HeisenbergDavenport_nat_mod_zero_le

open HeisenbergDavenport

theorem solution (p a1 a2 b1 b2 c1 c2 d : Nat)
    (hp : 3 ≤ p)
    (ha1 : a1 ≤ p - 1) (ha2 : a2 ≤ p - 1)
    (hb1 : b1 ≤ p - 1) (hb2 : b2 ≤ p - 1)
    (hc1 : c1 ≤ p - 1) (hc2 : c2 ≤ p - 1)
    (hd : d ≤ p - 1)
    (hlen_pos : 1 ≤ a1 + a2 + b1 + b2 + c1 + c2 + d)
    (hlen_le : a1 + a2 + b1 + b2 + c1 + c2 + d ≤ p)
    (hx0 : (a1 + a2 + c1 + c2) % p = 0)
    (hy0 : (b1 + b2 + c1 + c2) % p = 0) :
    (a2 + b2 + c2 + d) % p ≠ 0 := by
  by_cases hc0 : c1 + c2 = 0
  · have hx' : (a1 + a2) % p = 0 := by
      have hsum : a1 + a2 + c1 + c2 = a1 + a2 := by omega
      rwa [← hsum]
    have hy' : (b1 + b2) % p = 0 := by
      have hsum : b1 + b2 + c1 + c2 = b1 + b2 := by omega
      rwa [← hsum]
    have ha0 := nat_mod_zero_le (a1 + a2) p (by omega) (by omega) hx'
    have hb0 := nat_mod_zero_le (b1 + b2) p (by omega) (by omega) hy'
    rcases ha0 with ha0 | hap <;> rcases hb0 with hb0 | hbp
    · have hval : a2 + b2 + c2 + d = d := by omega
      rw [hval, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hval : a2 + b2 + c2 + d = b2 := by omega
      rw [hval, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hval : a2 + b2 + c2 + d = a2 := by omega
      rw [hval, Nat.mod_eq_of_lt (by omega)]
      omega
    · omega
  · by_cases hcp : c1 + c2 = p
    · have hval : a2 + b2 + c2 + d = c2 := by omega
      rw [hval, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hge1 := nat_mod_zero_ge (a1 + a2 + c1 + c2) p (by omega) hx0
      have hge2 := nat_mod_zero_ge (b1 + b2 + c1 + c2) p (by omega) hy0
      omega
