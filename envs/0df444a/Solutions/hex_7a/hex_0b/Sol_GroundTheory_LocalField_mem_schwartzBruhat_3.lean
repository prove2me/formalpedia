-- Prove2me | solution 3 for GroundTheory.LocalField.mem_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:49.23707+00:00
-- url     : https://prove2.me/submissions/d75d142f-0dcf-431c-a765-c21ffe330c47

import Mathlib
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_d8.hex_dd.Def_GroundTheory_LocalFields_LocalFourierSchwartz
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
open ValuativeRel MeasureTheory Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
theorem solution {f : K → ℂ} :
    f ∈ schwartzBruhat K ↔ IsLocallyConstant f ∧ HasCompactSupport f := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold schwartzBruhat; try unfold IsLocallyConstant; try unfold HasCompactSupport; first | tauto | simp_all | grind | aesop)
