-- Prove2me | solution 1 for RMT.matrixBernstein_quadratic_envelope_ae_of_spectral_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:45.567375+00:00
-- url     : https://prove2.me/submissions/f2df6aca-2f32-4955-9dcb-d9878285bf3e

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_19.hex_51.Thm_RMT_matrix_exp_le_quadratic_of_spectral_envelope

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
    {μ : Measure Ω} {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    (i : Fin N) {K l g : ℝ} (hK : 0 ≤ K)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    ∀ᵐ ω ∂μ,
      NormedSpace.exp (l • X i ω) ≤
        1 + l • X i ω + g • (X i ω) ^ 2 := by
  filter_upwards [hX_symmetric, h_norm_bound] with ω hω_symm hω_norm
  exact matrix_exp_le_quadratic_of_spectral_envelope hω_symm hK hω_norm hscalar
end RMT
