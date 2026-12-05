-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result81_upper_exponent_unbounded_poly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:20:34.476134+00:00
-- url     : https://prove2.me/submissions/43049b7f-1044-4cf9-bd64-ecff7c881890

import Theorems.hex_a3.hex_ea.Thm_Kyprianou_Ch08_StageB_source_result81_levy_exponent_unbounded_universe
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false
theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    {t : ℝ≥0} (ht : ¬ (∀ᵐ ω ∂P, A.X t ω ≤ 0)) (q : ℝ) :
    ∃ b : ℝ, 0 < b ∧ q < A.ψ b := by
  first | exact (_root_.Kyprianou.Ch08.StageB.source_result81_levy_exponent_unbounded_universe A ht q) | apply _root_.Kyprianou.Ch08.StageB.source_result81_levy_exponent_unbounded_universe <;> assumption
