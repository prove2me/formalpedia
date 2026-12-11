-- Prove2me | solution 1 for GKSLClosureThermalRicci.spin_j_thermal_erasure_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:03:35.525119+00:00
-- url     : https://prove2.me/submissions/84c50bc7-e858-4d81-b22c-130c417ddbf0

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (j2 g dnum dden : Int) :
    ((2 * g - 1) * dden - 2 * g * (j2 + 1) * dnum < dden) ↔
    ((g - 1) * dden < g * (j2 + 1) * dnum) := by
  have h1 : (2 * g - 1) * dden - dden = 2 * ((g - 1) * dden) := by grind
  have h2 : 2 * g * (j2 + 1) * dnum = 2 * (g * (j2 + 1) * dnum) := by grind
  omega
