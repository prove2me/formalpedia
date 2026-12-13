-- Prove2me | solution 2 for D4TrialityDuality.d4_foliation_coupling_octahedral_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.417351+00:00
-- url     : https://prove2.me/submissions/e43028e4-ab06-461b-8c67-543e2c78a9e7

import Mathlib
import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality
theorem solution :
    ((List.range 6).all (fun a =>
      (List.range 6).all (fun b =>
        folCouplingEntry a b == (if a == b || a + b == 5 then 0 else 24)))) = true ∧
    (List.range 6).all (fun a => matMul6 (fun _ => 1) a == 96 * 1) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 0 then 1 else if i == 5 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 1 then 1 else if i == 4 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a => matMul6 (fun i => if i == 2 then 1 else if i == 3 then -1 else 0) a == 0) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if i == 0 || i == 5 then 1 else if i == 1 || i == 4 then -1 else 0
      matMul6 v a == -48 * v a) = true ∧
    (List.range 6).all (fun a =>
      let v : Nat → Int := fun i => if i == 0 || i == 5 then 1 else if i == 2 || i == 3 then -1 else 0
      matMul6 v a == -48 * v a) = true := by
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
