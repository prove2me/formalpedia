-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.steiner_porism_rational_inversive_closures_n3_n4_n6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:18:00.021231+00:00
-- url     : https://prove2.me/submissions/ae87d18e-ad98-4511-b8e9-bd2c15844c90

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (R r d : Int) :
    (R ^ 2 + r ^ 2 - d ^ 2 = 14 * R * r ↔ (R - r) ^ 2 = d ^ 2 + 12 * R * r) ∧
    (R ^ 2 + r ^ 2 - d ^ 2 = 6 * R * r ↔ (R - r) ^ 2 = d ^ 2 + 4 * R * r) ∧
    (3 * (R ^ 2 + r ^ 2 - d ^ 2) = 10 * R * r ↔ 3 * (R - r) ^ 2 = 3 * d ^ 2 + 4 * R * r) ∧
    (3 * (R ^ 2 + r ^ 2 - d ^ 2) = 10 * R * r → d = 0 → 0 < r → r < R → R = 3 * r) := by
  refine ⟨⟨by intro h; grind, by intro h; grind⟩,
          ⟨by intro h; grind, by intro h; grind⟩,
          ⟨by intro h; grind, by intro h; grind⟩, ?_⟩
  intro h6 hd0 hrpos hlt
  rw [hd0] at h6
  have hfac : (R - 3 * r) * (3 * R - r) = 0 := by grind
  rcases Int.mul_eq_zero.mp hfac with h1 | h2
  · omega
  · omega
