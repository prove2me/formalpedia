-- Prove2me | solution 1 for RMT.subGaussianPsi2Norm_le_maxMatrixEntrySubGaussianPsi2Norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:51.164993+00:00
-- url     : https://prove2.me/submissions/f9bfab6f-06c8-4ee1-8be6-e918d95ee0c7

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_54.hex_8d.Thm_RMT_subGaussianPsi2Norm_le_maxFamilySubGaussianPsi2Norm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) (i : Fin m) (j : Fin n) :
    subGaussianPsi2Norm (A i j) μ ≤ maxMatrixEntrySubGaussianPsi2Norm A μ := by
  exact subGaussianPsi2Norm_le_maxFamilySubGaussianPsi2Norm
    (fun p : Fin m × Fin n => A p.1 p.2) μ (i, j)
end RMT
