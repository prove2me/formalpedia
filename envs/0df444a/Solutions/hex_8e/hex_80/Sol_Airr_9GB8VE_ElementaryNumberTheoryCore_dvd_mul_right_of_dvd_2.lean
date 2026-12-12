-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_mul_right_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:53:50.525656+00:00
-- url     : https://prove2.me/submissions/34660614-f65b-45f7-bbef-eb7295bcc82d

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {d a : Nat} (h : d ∣ a) (b : Nat) : d ∣ a * b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k * b, Nat.mul_assoc d k b⟩
