-- Prove2me | solution 2 for GroundTheory.LocalField.continuous_quasiChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:40:42.009546+00:00
-- url     : https://prove2.me/submissions/0e94a8e0-0404-4a56-807c-3c9fb3ba2a23

import Mathlib
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_f5.hex_28.Def_GroundTheory_LocalFields_LocalZetaChar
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
omit hχ
theorem solution (hχ : Continuous χ) : Continuous (χ⁻¹ : Kˣ →* ℂˣ) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
