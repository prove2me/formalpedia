-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.sum1_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:14:46.43467+00:00
-- url     : https://prove2.me/submissions/23afa6a4-6ca1-4126-b59c-11af3d2ae5a7

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum1, sum1, solution n (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]
