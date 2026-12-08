-- Prove2me | solution 3 for GlobalTheory.MomN.zc_eq_zcHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:13.625382+00:00
-- url     : https://prove2.me/submissions/63d86cea-bb35-4129-8957-e6e55c79f646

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold zcHom; first | rfl | omega | ring | norm_num | simp_all | grind)
