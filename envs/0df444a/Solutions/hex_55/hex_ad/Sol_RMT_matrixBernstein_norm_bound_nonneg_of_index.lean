-- Prove2me | solution 1 for RMT.matrixBernstein_norm_bound_nonneg_of_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:33.607313+00:00
-- url     : https://prove2.me/submissions/5ea4dfac-73ac-4b99-a00e-adb6e2e89e1c

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {K : ℝ} (i : Fin N)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    0 ≤ K := by
  rcases h_norm_bound.exists with ⟨ω, hω⟩
  exact (norm_nonneg (X i ω)).trans hω
end RMT
