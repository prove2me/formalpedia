-- Prove2me | solution 2 for GlobalTheory.MomN.zc_eq_zcHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:20.39822+00:00
-- url     : https://prove2.me/submissions/b89b6f73-1f3f-426f-b6f9-3def9fc62f41

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsPadicIntMatrixChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.MomN
theorem solution {q : ℕ} [Fact q.Prime] (x : ℤ_[q]) : zc x = zcHom q x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
