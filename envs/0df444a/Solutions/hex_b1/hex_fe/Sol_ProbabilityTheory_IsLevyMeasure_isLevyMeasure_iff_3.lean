-- Prove2me | solution 3 for ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:08.294227+00:00
-- url     : https://prove2.me/submissions/b5003d97-dadc-4006-b23c-acd4fed6574c

import Mathlib
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory Complex ComplexConjugate Finset Filter Topology Matrix ProbabilityTheory ProbabilityTheory.IsLevyMeasure
theorem solution {ν : Measure ℝ} :
    IsLevyMeasure ν ↔ ν {0} = 0 ∧ ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ⊤ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold IsLevyMeasure; try unfold ENNReal.ofReal; try unfold min; first | tauto | simp_all | grind | aesop)
