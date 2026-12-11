-- Prove2me | solution 1 for Airr_911T00.hyp_path_ten_bitflip_iso
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:46:07.017075+00:00
-- url     : https://prove2.me/submissions/936a333a-0e55-4909-8444-4ce3e3054906

import Mathlib.Tactic

theorem solution (w i : Nat) : (w + 1 + i) % 2 ≠ (w + i) % 2 := by omega
