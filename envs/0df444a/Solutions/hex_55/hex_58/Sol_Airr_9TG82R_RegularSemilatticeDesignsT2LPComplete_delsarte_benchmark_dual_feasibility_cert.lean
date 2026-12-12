-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.delsarte_benchmark_dual_feasibility_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:23:17.758185+00:00
-- url     : https://prove2.me/submissions/fdaff7a0-243c-4450-baf5-113822791ace

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution :
    checkHammingDelsarteFeas 4 2 [1, 0, 3, 2, 0] = true ∧
    checkHammingDelsarteFeas 6 2 [1, 0, 0, 4, 3, 0, 0] = true ∧
    checkHammingDelsarteFeas 8 2 [1, 0, 0, 0, 5, 4, 0, 0, 0] = true ∧
    checkHammingDelsarteFeas 6 3 [1, 0, 0, 0, 10, 4, 0] = true ∧
    checkHammingDelsarteFeas 9 3 [1, 0, 0, 0, 0, 0, 14, 6, 0, 0] = true ∧
    checkHammingDelsarteFeas 8 4 [1, 0, 0, 0, 0, 0, 21, 6, 0] = true ∧
    checkHammingDelsarteFeas 5 3 [2, 0, 0, 10, 15, 0] = true ∧
    checkHammingDelsarteFeas 8 3 [7, 0, 0, 0, 0, 48, 80, 0, 0] = true ∧
    checkHammingDelsarteFeas 7 2 [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkHammingDelsarteFeas 11 2 [1, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0] = true ∧
    checkH4s1DelsarteOpt 1 = true ∧
    checkH4s1DelsarteOpt 2 = true ∧
    checkH4s1DelsarteOpt 3 = true ∧
    checkJohnsonDelsarteFeas 6 3 [1, 3, 6, 0] = true ∧
    checkJohnsonDelsarteFeas 8 4 [2, 0, 15, 4, 0] = true ∧
    checkJohnsonDelsarteFeas 10 5 [4, 0, 15, 35, 0, 0] = true ∧
    checkJohnsonDelsarteFeas 12 6 [3, 0, 0, 32, 9, 0, 0] = true := by
  decide
