-- Prove2me | solution 2 for Kyprianou.Ch01.naturalSigma_eq_natFiltr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:18:23.987194+00:00
-- url     : https://prove2.me/submissions/73d3ea8b-7e55-4d7d-923a-8760f0084b5e

import Mathlib
import Definitions.hex_b8.hex_29.Def_Kyprianou_Ch01_McKeanBrownianStopping
import Definitions.hex_a8.hex_98.Def_PerfCorrMSQ_NaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Kyprianou.Ch01.naturalSigma X t = PerfCorrMSQ.natFiltr X t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
