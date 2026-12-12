-- Prove2me | solution 1 for UnconditionalPebbling.theorem_1_2_phi0_firstPos_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:04:44.515376+00:00
-- url     : https://prove2.me/submissions/9d640e93-ae9f-4461-9b21-e3a51e75a9ea

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_09.hex_31.Thm_UnconditionalPebbling_pebReach_total_le
import Theorems.hex_9e.hex_61.Thm_UnconditionalPebbling_theorem_1_2_phi0_firstPos_step

open UnconditionalPebbling

theorem solution {k : Nat} (hk : 1 ≤ k) {c c' : Config}
    (hr : PebReach (pathGraph k) c c') (htot' : 1 ≤ total k c') :
    phi0Scaled k c' + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c')) ≤
    phi0Scaled k c + 3 * (2 ^ (k - 1) - 2 ^ (k - 1 - firstPos k c)) := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | step hs hrest ih =>
    have htot2 : 1 ≤ total k _ := Nat.le_trans htot' (pebReach_total_le hrest)
    exact Nat.le_trans (ih htot') (theorem_1_2_phi0_firstPos_step hk hs htot2)
