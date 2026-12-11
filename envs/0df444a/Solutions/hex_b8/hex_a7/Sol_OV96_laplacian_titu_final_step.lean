-- Prove2me | solution 1 for OV96.laplacian_titu_final_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:15:12.643039+00:00
-- url     : https://prove2.me/submissions/59a82923-e557-47d6-8f13-050f96bce4da

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n T S L : Int)
    (_hn : 0 < n) (hT : 0 < T) (hTri : T ≤ 2 * S) (hTitu : 4 * (S * S) ≤ L * ((n - 1) * T + T)) :
    T ≤ n * L := by
  have h1 : T * T ≤ 2 * S * (2 * S) := Int.mul_le_mul hTri hTri (by omega) (by omega)
  have h3 : L * ((n - 1) * T + T) = (n * L) * T := by grind
  have : T * T ≤ (n * L) * T := by grind
  exact Int.le_of_mul_le_mul_right this hT
