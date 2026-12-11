-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.soN_vector_Hook_rank1_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:32:31.483339+00:00
-- url     : https://prove2.me/submissions/0e619cac-e240-4a52-bb50-ac8106480456

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18
import Theorems.hex_5e.hex_61.Thm_UniversalCommutatorClosureRicci_sq_nonneg

open UniversalCommutatorClosureRicci

theorem solution (N x y : Int) (hN : 3 ≤ N) :
    let k_num := 5 * N * N - 12 * N - 8
    let m11 := 4 * (N - 2) * (4 * N + 1) - k_num * 3
    let m12 := 4 * (N - 2) * (3 * (N - 1)) - k_num * 3
    let m22 := 4 * (N - 2) * (6 * N - 15) - k_num * 3
    (m11 * x * x + 2 * m12 * x * y + m22 * y * y =
      ((N + 4) * x - 3 * (N - 4) * y) * ((N + 4) * x - 3 * (N - 4) * y)) ∧
    (0 ≤ m11 * x * x + 2 * m12 * x * y + m22 * y * y) ∧
    (let zx := 3 * (N - 4); let zy := N + 4;
      3 * zx * zx + 6 * zx * zy + 3 * zy * zy = 48 * (N - 2) * (N - 2)) ∧
    (0 < 48 * (N - 2) * (N - 2)) := by
  have hsq := sq_nonneg ((N + 4) * x - 3 * (N - 4) * y)
  have hnorm : 0 < (N - 2) * (N - 2) := Int.mul_pos (by omega) (by omega)
  refine ⟨by grind, ?_, by grind, ?_⟩
  · have heq :
        (4 * (N - 2) * (4 * N + 1) - (5 * N * N - 12 * N - 8) * 3) * x * x +
        2 * (4 * (N - 2) * (3 * (N - 1)) - (5 * N * N - 12 * N - 8) * 3) * x * y +
        (4 * (N - 2) * (6 * N - 15) - (5 * N * N - 12 * N - 8) * 3) * y * y =
        ((N + 4) * x - 3 * (N - 4) * y) * ((N + 4) * x - 3 * (N - 4) * y) := by grind
    omega
  · have heq : 48 * (N - 2) * (N - 2) = 48 * ((N - 2) * (N - 2)) := by grind
    omega
