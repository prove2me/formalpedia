-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_mul_right_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:53:32.036366+00:00
-- url     : https://prove2.me/submissions/0e70d294-5a3f-4b08-a222-1844518d2e7c

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {d a : Nat} (h : d ∣ a) (b : Nat) : d ∣ a * b := Nat.dvd_trans h (Nat.dvd_mul_right a b)
