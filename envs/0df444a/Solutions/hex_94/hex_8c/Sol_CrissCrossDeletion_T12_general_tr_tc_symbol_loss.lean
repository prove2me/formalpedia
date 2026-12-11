-- Prove2me | solution 1 for CrissCrossDeletion.T12_general_tr_tc_symbol_loss
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:31:24.356116+00:00
-- url     : https://prove2.me/submissions/cc654a79-f054-47df-9a6d-1f9faec55ceb

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (m n tr tc : Nat) (hr : tr ≤ m) (hc : tc ≤ n) :
    m * n + tr * tc = (m - tr) * (n - tc) + tr * n + tc * m := by
  have hm' : m = (m - tr) + tr := (Nat.sub_add_cancel hr).symm
  have hn' : n = (n - tc) + tc := (Nat.sub_add_cancel hc).symm
  generalize m - tr = a at hm' ⊢
  generalize n - tc = b at hn' ⊢
  subst hm'
  subst hn'
  rw [Nat.add_mul a tr (b + tc), Nat.mul_add a b tc, Nat.mul_add tr b tc, Nat.mul_add tc a tr]
  have h2 : tc * a = a * tc := Nat.mul_comm tc a
  have h3 : tc * tr = tr * tc := Nat.mul_comm tc tr
  rw [h2, h3]
  omega
