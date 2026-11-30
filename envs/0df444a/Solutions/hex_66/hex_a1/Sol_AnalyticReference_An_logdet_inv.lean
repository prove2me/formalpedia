-- Prove2me | solution 1 for AnalyticReference.An.logdet_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:22.257031+00:00
-- url     : https://prove2.me/submissions/2a144d50-0642-492c-b9bf-c1838acabaa2

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_9f.hex_5b.Thm_AnalyticReference_An_det_eq_re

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
theorem _root_.solution {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosDef) :
    Real.log X⁻¹.det.re = -Real.log X.det.re := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv, det_eq_re hX, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re,
    Real.log_inv]
end AnalyticReference.An
