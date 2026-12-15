-- Prove2me | solution 1 for Helfgott.V12Endpoint.endpoint_finish
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:21:44.281422+00:00
-- url     : https://prove2.me/submissions/8d643e57-7d43-47d1-8f64-e1d1a8ac05b2

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12

open Real
open TernaryGoldbach.MinorArcs

set_option maxHeartbeats 4000000

theorem solution {L a sa m s : ℝ}
    (ha₀ : 0 < a) (haL : a ≤ L) (hsa₀ : 0 < sa) (hsa : sa ^ 2 ≤ a)
    (hms : m + s ≤ 1.413 * (a * sa))
    (hm : √(12 * a1F0 L * a1X0 L * a1B0 L) ≤ m)
    (hs : a1SEC L ≤ s) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  have hsaL : sa ≤ √L := by
    rw [Real.le_sqrt hsa₀.le (by linarith)]
    exact hsa.trans haL
  have hprod : a * sa ≤ L * √L :=
    mul_le_mul haL hsaL hsa₀.le (by linarith)
  calc
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ m + s := add_le_add hm hs
    _ ≤ 1.413 * (a * sa) := hms
    _ ≤ 1.413 * (L * √L) := mul_le_mul_of_nonneg_left hprod (by norm_num)

#print axioms solution
