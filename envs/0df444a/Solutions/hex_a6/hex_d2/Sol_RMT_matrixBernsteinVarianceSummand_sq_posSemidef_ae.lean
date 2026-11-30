-- Prove2me | solution 1 for RMT.matrixBernsteinVarianceSummand_sq_posSemidef_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:38:37.106433+00:00
-- url     : https://prove2.me/submissions/272d8f90-0156-4bdb-ac8a-eb4958e190b3

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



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
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} (i : Fin N)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    ∀ᵐ ω ∂μ, ((X i ω) ^ 2).PosSemidef := by
  filter_upwards [hX_symmetric] with ω hω
  have hsymm : (X i ω).IsSymm := by
    simpa using hω
  simpa [pow_two, hsymm.eq] using Matrix.posSemidef_self_mul_conjTranspose (X i ω)
end RMT
