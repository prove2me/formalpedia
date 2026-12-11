-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.soN_vector_V1_rank1_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:32:14.805195+00:00
-- url     : https://prove2.me/submissions/6adb21c4-1966-4e8f-97a5-060ab78f9c4a

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18
import Theorems.hex_5e.hex_61.Thm_UniversalCommutatorClosureRicci_sq_nonneg

open UniversalCommutatorClosureRicci

theorem solution (N x y : Int) (hN : 3 ≤ N) :
    let q1_11 := 2 * (N - 1) * (N + 2) * (N + 2)
    let q1_12 := 2 * (N - 1) * (N + 2) * (N - 2)
    let q1_22 := 2 * (N - 1) * (N - 2) * (N - 2)
    let q2_11 := (N - 1) * (N + 2) * (N * N + 3 * N + 6)
    let q2_12 := (N - 1) * (N - 1) * (N + 2) * (N - 2)
    let q2_22 := (N - 1) * (N - 2) * (N * N - 5 * N + 10)
    let k_num := N * N - 2 * N + 16
    let m11 := 4 * N * q2_11 - k_num * q1_11
    let m12 := 4 * N * q2_12 - k_num * q1_12
    let m22 := 4 * N * q2_22 - k_num * q1_22
    (m11 * x * x + 2 * m12 * x * y + m22 * y * y =
      2 * (N - 1) * (N - 2) * (N + 2) * (((N + 4) * x + (N - 4) * y) * ((N + 4) * x + (N - 4) * y))) ∧
    (0 ≤ m11 * x * x + 2 * m12 * x * y + m22 * y * y) ∧
    (let zx := -(N - 4); let zy := N + 4;
      q1_11 * zx * zx + 2 * q1_12 * zx * zy + q1_22 * zy * zy = 32 * (N - 1) * N * N) := by
  have hsq := sq_nonneg ((N + 4) * x + (N - 4) * y)
  have hpref : 0 < 2 * (N - 1) * (N - 2) * (N + 2) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hprod : 0 ≤ (2 * (N - 1) * (N - 2) * (N + 2)) * (((N + 4) * x + (N - 4) * y) * ((N + 4) * x + (N - 4) * y)) :=
    Int.mul_nonneg (by omega) hsq
  refine ⟨by grind, ?_, by grind⟩
  have heq :
      (4 * N * ((N - 1) * (N + 2) * (N * N + 3 * N + 6)) - (N * N - 2 * N + 16) * (2 * (N - 1) * (N + 2) * (N + 2))) * x * x +
      2 * (4 * N * ((N - 1) * (N - 1) * (N + 2) * (N - 2)) - (N * N - 2 * N + 16) * (2 * (N - 1) * (N + 2) * (N - 2))) * x * y +
      (4 * N * ((N - 1) * (N - 2) * (N * N - 5 * N + 10)) - (N * N - 2 * N + 16) * (2 * (N - 1) * (N - 2) * (N - 2))) * y * y =
      (2 * (N - 1) * (N - 2) * (N + 2)) * (((N + 4) * x + (N - 4) * y) * ((N + 4) * x + (N - 4) * y)) := by grind
  omega
