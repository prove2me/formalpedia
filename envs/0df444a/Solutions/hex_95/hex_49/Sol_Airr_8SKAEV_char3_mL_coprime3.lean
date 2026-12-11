-- Prove2me | solution 1 for Airr_8SKAEV.char3_mL_coprime3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:51:57.445249+00:00
-- url     : https://prove2.me/submissions/7de94243-95b1-4b5d-9cde-6d3fb9fddaf4

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV
import Theorems.hex_8d.hex_fe.Thm_Airr_8SKAEV_pow3_even_dvd_9
import Theorems.hex_e5.hex_99.Thm_Airr_8SKAEV_pow3_even_mod4

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 1) :
    let q := 3 ^ (2 * s)
    (9 * q - 1) / 4 % 3 = 2 := by
  intro q
  have h9 : 9 ∣ q := pow3_even_dvd_9 s hs
  have hm4 : q % 4 = 1 := pow3_even_mod4 s
  rcases h9 with ⟨k, hk⟩
  have hq9 : q ≥ 9 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) (by omega : 2 ≤ 2 * s)
    omega
  omega
