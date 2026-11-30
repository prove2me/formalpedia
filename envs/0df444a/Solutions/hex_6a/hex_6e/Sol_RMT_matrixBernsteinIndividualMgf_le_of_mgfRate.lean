-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_le_of_mgfRate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:06:41.353827+00:00
-- url     : https://prove2.me/submissions/804a27a5-adb4-4525-ba97-2d79eccd16e5

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_dc.hex_81.Thm_RMT_matrixBernstein_scalar_mgfRate_envelope
import Theorems.hex_73.hex_e4.Thm_RMT_matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope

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
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {K l : ℝ}
    (hden : 0 < 1 - |l| * K / 3) (hK : 0 ≤ K)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp
        (matrixBernsteinMgfRate K l • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  exact matrixBernsteinIndividualMgf_le_of_mgfRate_scalar_envelope μ X i
    hden.le hK h_exp_int h_X_int h_X2_int h_mean_zero hX_symmetric h_norm_bound
    (fun x hx => matrixBernstein_scalar_mgfRate_envelope (K := K) (l := l) hden hx)
end RMT
