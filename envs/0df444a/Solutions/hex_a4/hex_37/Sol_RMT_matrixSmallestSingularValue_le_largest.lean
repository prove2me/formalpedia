-- Prove2me | solution 1 for RMT.matrixSmallestSingularValue_le_largest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:16.978339+00:00
-- url     : https://prove2.me/submissions/9cf66337-1649-4f4b-ba0d-ea7c4f6b0839

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixSmallestSingularValue A ≤ matrixLargestSingularValue A := by
  unfold matrixSmallestSingularValue matrixLargestSingularValue matrixSingularValue
  exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le (n - 1))
end RMT
