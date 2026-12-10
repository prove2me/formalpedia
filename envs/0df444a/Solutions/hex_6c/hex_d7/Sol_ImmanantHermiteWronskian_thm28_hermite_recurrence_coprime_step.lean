-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm28_hermite_recurrence_coprime_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:39:17.272386+00:00
-- url     : https://prove2.me/submissions/e9c185fb-1d16-4caa-af1e-4614ec52787b

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (m : Nat) (hm : 1 ≤ m) (hnext hcur hprev : Int)
    (hrec : hnext = 2 * hcur - (2 * (m : Int)) * hprev) (h1 : hnext = 0) (h2 : hcur = 0) :
    hprev = 0 := by
  rw [h1, h2] at hrec
  have hmul : (2 * (m : Int)) * hprev = 0 := by omega
  have h2m : (2 * (m : Int)) ≠ 0 := by omega
  cases Int.mul_eq_zero.mp hmul with
  | inl h => exact absurd h h2m
  | inr h => exact h
