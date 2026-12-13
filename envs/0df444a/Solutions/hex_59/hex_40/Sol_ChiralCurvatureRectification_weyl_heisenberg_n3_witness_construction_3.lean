-- Prove2me | solution 3 for ChiralCurvatureRectification.weyl_heisenberg_n3_witness_construction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:20.014396+00:00
-- url     : https://prove2.me/submissions/d12bb721-391c-4564-b687-c315de546711

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution :
    (∀ i j : Fin 3, matH iHWitness i j = ZOmega.neg (iHWitness i j)) ∧
    (matTr3 iHWitness = ZOmega.zero) ∧
    (∀ a c : Fin 8, matTr3 (matMul3 (matH (whBasis c)) (whBasis a)) =
      if a = c then ⟨3, 0⟩ else ZOmega.zero) ∧
    (∀ a c : Fin 8,
      ZOmega.scale (6 * sqWitness a * sqWitness c) (mInt a c) =
      ZOmega.scale (120 * (sqWitness a * sqWitness a - sqWitness c * sqWitness c))
        (threeAlphaWitness a c)) ∧
    (∀ a c : Fin 8, mInt a c = ZOmega.conj (mInt c a)) ∧
    (∀ a : Fin 8, mInt a a = ZOmega.zero) := by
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
