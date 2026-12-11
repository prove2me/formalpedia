-- Prove2me | solution 1 for BarnardSteinerbergerSharp.balance_G_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:50:03.730855+00:00
-- url     : https://prove2.me/submissions/8c7b1c6a-ec8e-42e8-b74f-7f793ced40e7

theorem solution (om one_p_2t2 P Q : Int) :
    om * one_p_2t2 - 4 * P * Q = 0 ↔ om * one_p_2t2 = 4 * P * Q :=
  ⟨fun h => by omega, fun h => by omega⟩
