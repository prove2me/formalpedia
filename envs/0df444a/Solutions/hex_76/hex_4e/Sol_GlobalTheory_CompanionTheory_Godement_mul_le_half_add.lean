-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Godement.mul_le_half_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:33:24.405485+00:00
-- url     : https://prove2.me/submissions/7f634269-a01f-4720-a33a-f12303d9a9c1

import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_9a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqIntegralSmulLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Godement
namespace GlobalTheory.CompanionTheory.Godement
theorem _root_.solution (a b : ℝ≥0∞) : a * b ≤ 2⁻¹ * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.young_inequality a b Real.HolderConjugate.two_two
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat] at h
  calc a * b ≤ a ^ 2 / 2 + b ^ 2 / 2 := h
    _ = 2⁻¹ * (a ^ 2 + b ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (a ^ 2), mul_comm (b ^ 2), mul_add]
end GlobalTheory.CompanionTheory.Godement
