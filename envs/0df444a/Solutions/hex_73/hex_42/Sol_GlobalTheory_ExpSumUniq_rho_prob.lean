-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.rho_prob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:58:08.181854+00:00
-- url     : https://prove2.me/submissions/16abb428-2fe0-48ec-b08a-be36de089faa

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (rho R) := by
  constructor
  rw [rho, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using hR) ENNReal.ofReal_ne_top
end GlobalTheory.ExpSumUniq
