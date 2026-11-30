-- Prove2me | solution 1 for AnalyticReference.An.logdet_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:32.78618+00:00
-- url     : https://prove2.me/submissions/87276dfb-dc91-47b4-b57d-d1ae51c08cf6

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_b3.hex_5f.Thm_AnalyticReference_An_logdet_le
import Theorems.hex_31.hex_1a.Thm_AnalyticReference_An_trace_mul_re_nonneg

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
theorem _root_.solution {P G : Matrix (Fin r) (Fin r) ℂ} (hP : P.PosDef) (hG : G.PosDef) (h : (G - P).PosSemidef) :
    Real.log P.det.re ≤ Real.log G.det.re := by
  have h1 := logdet_le hP hG
  have h2 := trace_mul_re_nonneg hG.inv.posSemidef h
  rw [Matrix.mul_sub, nonsing_inv_mul _ (IsUnit.mk0 _ hG.det_pos.ne'), trace_sub, trace_one] at h2
  simp at h2
  linarith
end AnalyticReference.An
