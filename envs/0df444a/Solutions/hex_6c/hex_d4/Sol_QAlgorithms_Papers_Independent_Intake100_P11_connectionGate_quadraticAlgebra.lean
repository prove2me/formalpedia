-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.connectionGate_quadraticAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:47:21.249746+00:00
-- url     : https://prove2.me/submissions/d40e614d-4771-4e85-9a8a-ea2a93c93816

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF p.8, Eq.(16): SUPPORTING ideal connection algebra, including every
symmetric position-quadratic gate and disabling eta. The operational node is
deferred, not replaced by this identity. Corrected prose sign documented above. -/
theorem solution :
    (∀ kappa1 kappa2 eta : ℝ,
      connectionMatrix kappa1 kappa2 eta =
        Matrix.fromBlocks (-(connectionQuadratic kappa1 kappa2 eta)) (-1 : Mat2) 1 0 ∧
      (connectionMatrix kappa1 kappa2 eta).transpose * fourierTwo *
        connectionMatrix kappa1 kappa2 eta = fourierTwo ∧
      ∀ x : Fin 2 → ℝ,
        (∑ i, ∑ j, x i * connectionQuadratic kappa1 kappa2 eta i j * x j) =
          kappa1 * (x 0) ^ 2 + kappa2 * (x 1) ^ 2 - eta * (x 0 + x 1) ^ 2) ∧
    (∀ K : Mat2, K.transpose = K →
      ∃ kappa1 kappa2 eta : ℝ, connectionQuadratic kappa1 kappa2 eta = K) ∧
    (∀ kappa1 kappa2 : ℝ,
      connectionMatrix kappa1 kappa2 0 =
        Matrix.fromBlocks (!![-kappa1, 0; 0, -kappa2] : Mat2) (-1 : Mat2) 1 0) := by
  have block (u v e : ℝ) : connectionMatrix u v e = Matrix.fromBlocks
      (-(connectionQuadratic u v e)) (-1 : Mat2) 1 0 := by
    simp [connectionMatrix, fourierTwo, positionShear, Matrix.fromBlocks_multiply]
  refine ⟨?_, ?_, ?_⟩
  · intro u v e
    have symmK : (connectionQuadratic u v e).transpose = connectionQuadratic u v e := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    refine ⟨block u v e, ?_, ?_⟩
    · simp [block, fourierTwo, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, symmK]
    · intro x
      norm_num [Fin.sum_univ_two, connectionQuadratic] <;> ring
  · intro K hK
    have h : K 1 0 = K 0 1 := congrArg (fun L : Mat2 => L 0 1) hK
    refine ⟨K 0 0 - K 0 1, K 1 1 - K 0 1, -K 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [connectionQuadratic, h]
  · intro u v
    rw [block]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [connectionQuadratic]
