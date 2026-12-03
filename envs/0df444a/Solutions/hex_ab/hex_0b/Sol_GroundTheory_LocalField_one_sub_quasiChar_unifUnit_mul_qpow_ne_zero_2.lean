-- Prove2me | solution 2 for GroundTheory.LocalField.one_sub_quasiChar_unifUnit_mul_qpow_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:49:45.051+00:00
-- url     : https://prove2.me/submissions/0418e2eb-6aa4-4ab7-9bd9-4f4b88c59558

import Mathlib
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Theorems.hex_34.hex_14.Thm_GroundTheory_LocalField_norm_quasiChar_unifUnit_mul_qpow_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (χ : Kˣ →* ℂˣ)
variable {χ}
variable (hχ : Continuous χ)
include hχ
namespace GroundTheory.LocalField
theorem _root_.solution {s : ℂ}
    (hs : -quasiCharExponent χ < s.re) :
    1 - ((χ (unifUnit K) : ℂˣ) : ℂ) * (residueCard K : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have := norm_quasiChar_unifUnit_mul_qpow_lt_one hχ hs
  rw [← sub_eq_zero.mp h, norm_one] at this
  exact lt_irrefl _ this
end GroundTheory.LocalField
