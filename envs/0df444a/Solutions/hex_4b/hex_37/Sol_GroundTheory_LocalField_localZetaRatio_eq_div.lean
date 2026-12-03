-- Prove2me | solution 1 for GroundTheory.LocalField.localZetaRatio_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:19.203656+00:00
-- url     : https://prove2.me/submissions/2f387d42-71cd-4370-8dec-1d2552ad57ae

import Mathlib
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
import Definitions.hex_f8.hex_e2.Def_GroundTheory_LocalFields_LocalZetaIntegral
import Theorems.hex_c5.hex_f9.Thm_GroundTheory_LocalField_localLFactor_ne_zero
import Theorems.hex_3f.hex_f5.Thm_GroundTheory_LocalField_localZeta_eq_localLFactor_mul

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
variable [MeasurableSpace K] [BorelSpace K]
variable {f : K → ℂ} {χ : Kˣ →* ℂˣ}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : f ∈ schwartzBruhat K) (hχ : Continuous χ) {s : ℂ}
    (hs : -quasiCharExponent χ < s.re) :
    localZetaRatio f χ s = localZeta f χ s / localLFactor χ s := by
  rw [localZeta_eq_localLFactor_mul hf hχ hs, mul_div_cancel_left₀ _ (localLFactor_ne_zero hχ hs)]
end GroundTheory.LocalField
