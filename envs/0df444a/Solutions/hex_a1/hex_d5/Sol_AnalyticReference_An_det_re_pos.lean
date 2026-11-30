-- Prove2me | solution 1 for AnalyticReference.An.det_re_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:20.512481+00:00
-- url     : https://prove2.me/submissions/ae25f8ca-f376-479f-b7c5-a6027c3b9930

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
theorem _root_.solution {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosDef) : 0 < X.det.re :=
  (Complex.pos_iff.1 hX.det_pos).1
end AnalyticReference.An
