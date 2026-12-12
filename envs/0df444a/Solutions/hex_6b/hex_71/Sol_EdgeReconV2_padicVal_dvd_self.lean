-- Prove2me | solution 1 for EdgeReconV2.padicVal_dvd_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:27:13.216293+00:00
-- url     : https://prove2.me/submissions/257f2f64-2369-457e-997b-45ec77e58fff

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_33.hex_51.Thm_EdgeReconV2_padicVal_dvd

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (p : Nat) (hp : 2 ≤ p) (m : Nat) (hm : 0 < m) :
    p ^ (padicVal p hp m) ∣ m ∧ ¬ (p ^ (padicVal p hp m + 1) ∣ m) :=
  padicVal_dvd p hp m m (Nat.le_refl m) hm
