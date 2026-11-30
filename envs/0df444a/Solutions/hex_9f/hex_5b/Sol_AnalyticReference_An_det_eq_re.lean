-- Prove2me | solution 1 for AnalyticReference.An.det_eq_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:15:04.491139+00:00
-- url     : https://prove2.me/submissions/454bf129-62f2-4449-9863-810c07e7266c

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
theorem _root_.solution {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosDef) : X.det = (X.det.re : ℂ) :=
  Complex.ext (by simp) (by simpa using (Complex.pos_iff.1 hX.det_pos).2.symm)
end AnalyticReference.An
