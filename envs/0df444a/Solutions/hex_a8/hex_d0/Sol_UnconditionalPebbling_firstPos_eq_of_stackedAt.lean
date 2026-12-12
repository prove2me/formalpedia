-- Prove2me | solution 1 for UnconditionalPebbling.firstPos_eq_of_stackedAt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:04:10.958586+00:00
-- url     : https://prove2.me/submissions/189f6592-9775-4fd6-9f33-833d0dfff6e1

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_72.hex_ac.Thm_UnconditionalPebbling_firstPos_spec
import Theorems.hex_b7.hex_83.Thm_UnconditionalPebbling_total_of_stackedAt

open UnconditionalPebbling

theorem solution {k z : Nat} {c : Config} (hst : IsStackedAt k c z) :
    firstPos k c = z := by
  have hk : 1 ≤ k := by have := hst.1; omega
  have htot : 1 ≤ total k c := by rw [total_of_stackedAt hst]; exact hst.2.1
  obtain ⟨hflt, hfpos, hf0⟩ := firstPos_spec k hk c htot
  by_cases hlt : firstPos k c < z
  · have := hst.2.2 (firstPos k c) hflt (Nat.ne_of_lt hlt); omega
  · by_cases hgt : z < firstPos k c
    · have := hf0 z hgt; have := hst.2.1; omega
    · omega
