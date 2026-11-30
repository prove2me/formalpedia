-- Prove2me | solution 1 for MetricTSPSublinear.port_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:36:16.077434+00:00
-- url     : https://prove2.me/submissions/050bf731-da73-4770-9195-174921c4c6ec

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

theorem solution {ℓ : ℝ} {G : ℕ} (hℓ : 0 < ℓ) (hG : 0 < G) (Λ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ i ∈ Finset.range G, ∑ j ∈ Finset.range G,
        (MTSPCD.portCount Λ ℓ (MTSPCD.radius ℓ G i) (MTSPCD.shift ℓ G j) a b : ℝ)) / (G : ℝ) ^ 2 ≤
      3 * (b - a) / ℓ + 3 / G :=
  MTSPCD.avg_portCount_le hℓ hG Λ hab
