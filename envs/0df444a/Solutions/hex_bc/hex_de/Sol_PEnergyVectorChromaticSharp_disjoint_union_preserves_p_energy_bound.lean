-- Prove2me | solution 1 for PEnergyVectorChromaticSharp.disjoint_union_preserves_p_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:25:51.306778+00:00
-- url     : https://prove2.me/submissions/50295c7f-17c2-4233-8757-69896e8b2cca

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem solution
    (U E1p E1m E2p E2m a b : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : E1p ≤ U * E1m) (h2 : E2p ≤ U * E2m) :
    a * E1p + b * E2p ≤ U * (a * E1m + b * E2m) := by
  have ha1 := Int.mul_le_mul_of_nonneg_left h1 ha
  have hb1 := Int.mul_le_mul_of_nonneg_left h2 hb
  have e1 : a * (U * E1m) = U * (a * E1m) := by ac_rfl
  have e2 : b * (U * E2m) = U * (b * E2m) := by ac_rfl
  rw [Int.mul_add]; omega
