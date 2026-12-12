-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm01_heatbath_pairwise_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:18:18.201359+00:00
-- url     : https://prove2.me/submissions/b135aa80-04cd-49ab-9bf2-d075245de999

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ
import Theorems.hex_2b.hex_e4.Thm_NonTracialAsymmetricBsm_int_mul_pos

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (D u v : Int)
    (hu : 0 < u) (hv : 0 < v) (hsum : u + v < D) :
    0 < (D - v) * v + (D - u) * u - 2 * u * v := by
  have h1 : (D - v) * v + (D - u) * u - 2 * u * v =
      (u + v) * (D - (u + v)) := by grind
  rw [h1]
  exact int_mul_pos (by omega) (by omega)
