-- Prove2me | solution 1 for RMT.matrixBernsteinNormEventAESubsetUpperLower_of_summands_isHermitian_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:16.634146+00:00
-- url     : https://prove2.me/submissions/6f62f1c1-f9c1-45e7-a6eb-23fe7880a4c7

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_fc.hex_70.Thm_RMT_matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae
import Theorems.hex_43.hex_02.Thm_RMT_matrixBernsteinSum_isHermitian_ae

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    {μ : Measure Ω} (hn : 0 < n) {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX_symmetric : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    matrixBernsteinNormEventAESubsetUpperLower μ hn X :=
  matrixBernsteinNormEventAESubsetUpperLower_of_sum_isHermitian_ae hn
    (matrixBernsteinSum_isHermitian_ae (X := X) (μ := μ) hX_symmetric)
end RMT
