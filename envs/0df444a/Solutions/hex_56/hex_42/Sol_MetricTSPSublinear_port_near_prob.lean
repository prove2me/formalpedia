-- Prove2me | solution 1 for MetricTSPSublinear.port_near_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:40:42.721319+00:00
-- url     : https://prove2.me/submissions/cd2f28a5-2bbd-4cd2-8762-a55abc8164af

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

theorem solution {ℓ : ℝ} {G : ℕ} (hℓ : 0 < ℓ) (hG : 0 < G) (Λ x : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((((Finset.range G ×ˢ Finset.range G).filter (fun p : ℕ × ℕ =>
        ∃ y ∈ MTSPCD.ports Λ ℓ (MTSPCD.radius ℓ G p.1) (MTSPCD.shift ℓ G p.2), |y - x| ≤ ρ)).card : ℝ)) /
        (G : ℝ) ^ 2 ≤ 6 * ρ / ℓ + 3 / G :=
  MTSPCD.avg_port_near_le hℓ hG Λ x hρ
