-- Prove2me | solution 1 for GlobalTheory.TsumCpowHol.rpow_le_rpow_add_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:05:33.582942+00:00
-- url     : https://prove2.me/submissions/239530ef-01e1-4486-9267-fd78efd3ed84

import Mathlib
import Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirichletSeriesIntegralHolomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric
open GlobalTheory GlobalTheory.TsumCpowHol
namespace GlobalTheory.TsumCpowHol
theorem _root_.solution (c lo hi σ : ℝ) (hc : 0 < c) (h1 : lo ≤ σ) (h2 : σ ≤ hi) :
    c ^ σ ≤ c ^ lo + c ^ hi := by
  rcases le_or_gt 1 c with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    have := Real.rpow_nonneg hc.le lo
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hc h.le h1
    have := Real.rpow_nonneg hc.le hi
    linarith
end GlobalTheory.TsumCpowHol
