-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result81_upper_marginals_antitone_poly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:20:33.1329+00:00
-- url     : https://prove2.me/submissions/5ac27dcd-63cb-40bb-a19c-0cea43b0f07a

import Theorems.hex_e7.hex_32.Thm_Kyprianou_Ch08_StageB_source_result81_levy_marginals_antitone_universe
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false
theorem _root_.solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (h : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, A.X t ω ≤ 0) :
    ∀ᵐ ω ∂P, Antitone (fun t : ℝ≥0 => A.X t ω) := by
  first | exact (_root_.Kyprianou.Ch08.StageB.source_result81_levy_marginals_antitone_universe A h) | apply _root_.Kyprianou.Ch08.StageB.source_result81_levy_marginals_antitone_universe <;> assumption
