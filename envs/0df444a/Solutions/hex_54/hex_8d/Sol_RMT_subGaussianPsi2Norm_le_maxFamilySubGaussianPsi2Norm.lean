-- Prove2me | solution 1 for RMT.subGaussianPsi2Norm_le_maxFamilySubGaussianPsi2Norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:13.770355+00:00
-- url     : https://prove2.me/submissions/fa89da41-cb1d-4221-a099-6234ddb3143f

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
namespace RMT
theorem _root_.solution {ι : Type*} [Fintype ι]
    (X : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) :
    subGaussianPsi2Norm (X i) μ ≤ maxFamilySubGaussianPsi2Norm X μ := by
  classical
  unfold maxFamilySubGaussianPsi2Norm
  rw [dif_pos (show (Finset.univ : Finset ι).Nonempty from ⟨i, Finset.mem_univ i⟩)]
  exact Finset.le_sup' (f := fun i => subGaussianPsi2Norm (X i) μ) (Finset.mem_univ i)
end RMT
