-- Prove2me | solution 1 for AnalyticReference.An.logdet_le_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:41:57.720644+00:00
-- url     : https://prove2.me/submissions/057cf65f-30c9-4d40-8bc0-37550300485d

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {Z : Matrix (Fin r) (Fin r) ℂ} (hZ : Z.PosDef) :
    Real.log Z.det.re ≤ Z.trace.re - r := by
  have h1 : Z.det.re = ∏ i, hZ.1.eigenvalues i := by
    rw [hZ.1.det_eq_prod_eigenvalues]
    have : (∏ i, (RCLike.ofReal (hZ.1.eigenvalues i) : ℂ)) = ((∏ i, hZ.1.eigenvalues i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  have h2 : Z.trace.re = ∑ i, hZ.1.eigenvalues i := by
    rw [hZ.1.trace_eq_sum_eigenvalues]
    have : (∑ i, (RCLike.ofReal (hZ.1.eigenvalues i) : ℂ)) = ((∑ i, hZ.1.eigenvalues i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [h1, h2, Real.log_prod fun i _ => (hZ.eigenvalues_pos i).ne']
  have h3 : ∑ i, Real.log (hZ.1.eigenvalues i) ≤ ∑ i, (hZ.1.eigenvalues i - 1) :=
    Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hZ.eigenvalues_pos i)
  simpa [Finset.sum_sub_distrib] using h3
end AnalyticReference.An
