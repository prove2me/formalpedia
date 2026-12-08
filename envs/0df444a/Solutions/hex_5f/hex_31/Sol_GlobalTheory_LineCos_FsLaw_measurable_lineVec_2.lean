-- Prove2me | solution 2 for GlobalTheory.LineCos.FsLaw.measurable_lineVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:29:49.49949+00:00
-- url     : https://prove2.me/submissions/e7625436-9830-46c1-97c0-05b56d77437a

import Mathlib
import Definitions.hex_94.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCosSq
import Definitions.hex_52.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StereographicMeasureChange
import Definitions.hex_2b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MobiusChangeOfVariables
import Definitions.hex_0a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosineSquarePushforwardUniform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LineCos GlobalTheory.LineCos.FsLaw
open GlobalTheory.LineCos
theorem solution (s : Bool) (i : Fin 2) : Measurable fun x : ℂ => lineVec s x i := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lineVec; first | fun_prop | continuity | measurability | simp_all | aesop)
