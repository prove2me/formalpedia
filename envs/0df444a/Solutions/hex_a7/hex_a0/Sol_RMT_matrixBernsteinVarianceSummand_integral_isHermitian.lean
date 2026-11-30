-- Prove2me | solution 1 for RMT.matrixBernsteinVarianceSummand_integral_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:45.164363+00:00
-- url     : https://prove2.me/submissions/5c551697-062c-4c41-938d-1d780e86e946

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_a6.hex_d2.Thm_RMT_matrixBernsteinVarianceSummand_sq_posSemidef_ae
import Theorems.hex_90.hex_d1.Thm_Matrix_integral_posSemidef_of_ae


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
    (h_square_integrable : Integrable (fun ω => (X i ω) ^ 2) μ)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian) :
    (∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian :=
  (Matrix.integral_posSemidef_of_ae h_square_integrable
    (matrixBernsteinVarianceSummand_sq_posSemidef_ae i hX_symmetric)).1
end RMT
