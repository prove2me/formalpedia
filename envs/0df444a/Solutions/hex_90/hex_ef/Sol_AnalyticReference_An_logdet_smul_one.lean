-- Prove2me | solution 1 for AnalyticReference.An.logdet_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:30:53.424378+00:00
-- url     : https://prove2.me/submissions/9379d436-e96a-4f51-b2e2-f869af07efe1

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
theorem _root_.solution {c : ℝ} (hc : 0 < c) :
    Real.log ((c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).det.re = r * Real.log c := by
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow, Complex.ofReal_re, Real.log_pow]
end AnalyticReference.An
