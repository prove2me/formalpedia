-- Prove2me | solution 1 for GKSLClosureThermalRicci.davies_k3_glauber_sign_change_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:03:46.88177+00:00
-- url     : https://prove2.me/submissions/3452d8a8-0319-4c24-b71d-ad38d9bc391f

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution :
    let P (p q : Int) := 5 * p * p * p + 3 * p * p * q + 3 * p * q * q - q * q * q
    (P 6 25 < 0) ∧ (0 < P 1 4) ∧
    (∀ x y : Int,
      (5 * y * y * y + 3 * y * y + 3 * y - 1) - (5 * x * x * x + 3 * x * x + 3 * x - 1)
      = (y - x) * (5 * (y * y + y * x + x * x) + 3 * (y + x) + 3)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro x y; grind
