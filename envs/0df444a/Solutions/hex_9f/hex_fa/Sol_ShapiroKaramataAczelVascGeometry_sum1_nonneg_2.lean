-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sum1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:13:55.601102+00:00
-- url     : https://prove2.me/submissions/1e57f340-3ff4-423f-9ad8-b58bd99066e6

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution {f : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := solution n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega
