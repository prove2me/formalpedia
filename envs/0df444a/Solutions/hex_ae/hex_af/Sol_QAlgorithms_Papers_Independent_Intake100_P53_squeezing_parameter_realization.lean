-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P53.squeezing_parameter_realization
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T02:53:10.876846+00:00
-- url     : https://prove2.me/submissions/bab847df-5296-4abe-b0e1-23596d5bd39d

import Definitions.hex_f7.hex_e0.Def_QAlgorithms_Papers_Independent_Intake100_P53

noncomputable section

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39

open QAlgorithms.Papers.Independent.Intake100.P53

open scoped ComplexConjugate Matrix

attribute [local instance] Classical.propDecidable

theorem solution (eta : ℝ) (he : 0 < eta) (he1 : eta < 1) :
    ∀ delta : ℝ, 0 ≤ delta → ∃ r0 : ℝ, 0 ≤ r0 ∧
      delta = 2 * (1 - eta) * Real.sinh r0 ^ 2 := by
  intro delta hd
  have hpos : 0 < 2 * (1 - eta) := by nlinarith [he, he1]
  let x : ℝ := delta / (2 * (1 - eta))
  have hx : 0 ≤ x := by positivity
  let r0 : ℝ := Real.arsinh (Real.sqrt x)
  refine ⟨r0, ?_, ?_⟩
  · rw [← Real.sinh_nonneg_iff]
    dsimp [r0]
    rw [Real.sinh_arsinh]
    exact Real.sqrt_nonneg x
  · have hsinh : Real.sinh r0 ^ 2 = x := by
      dsimp [r0]
      rw [Real.sinh_arsinh]
      exact Real.sq_sqrt hx
    rw [hsinh]
    dsimp [x]
    have h1 : (1 - eta) ≠ 0 := by linarith
    field_simp [h1]

end
