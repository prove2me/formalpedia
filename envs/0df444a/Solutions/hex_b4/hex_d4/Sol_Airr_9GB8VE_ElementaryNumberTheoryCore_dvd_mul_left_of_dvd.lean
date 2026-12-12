-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_mul_left_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:54:01.841174+00:00
-- url     : https://prove2.me/submissions/a85bad60-71d9-4b71-aa71-0eb3700e95ba

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_8e.hex_80.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_mul_right_of_dvd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {d b : Nat} (h : d ∣ b) (a : Nat) : d ∣ a * b := by
  rw [Nat.mul_comm]
  exact dvd_mul_right_of_dvd h a
