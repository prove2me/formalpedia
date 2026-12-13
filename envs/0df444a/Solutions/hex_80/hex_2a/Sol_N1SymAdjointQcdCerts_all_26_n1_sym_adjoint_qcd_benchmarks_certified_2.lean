-- Prove2me | solution 2 for N1SymAdjointQcdCerts.all_26_n1_sym_adjoint_qcd_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.054395+00:00
-- url     : https://prove2.me/submissions/6b426a7c-52e0-4318-a60d-fe0cccd86ae1

import Mathlib
import Definitions.hex_d9.hex_81.Def_N1SymAdjointQcdCerts_9B0RCN

open N1SymAdjointQcdCerts
theorem solution :
    (check_z2_parity_d3 = true /\ check_z2_parity_d4 = true /\ check_adjoint_casimir_and_ricci = true) /\
    check_table1_confinement = true /\
    check_table2_free_energy = true /\
    check_table3_planar_curvature = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
