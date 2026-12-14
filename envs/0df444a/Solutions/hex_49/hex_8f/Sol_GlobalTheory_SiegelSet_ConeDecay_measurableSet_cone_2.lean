-- Prove2me | solution 2 for GlobalTheory.SiegelSet.ConeDecay.measurableSet_cone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:27:26.667539+00:00
-- url     : https://prove2.me/submissions/6a9fff0f-6a1c-4e61-90ac-dd9335f38fb1

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeIntegralFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.ConeDecay
theorem solution (r : ℕ) (c : ℝ) : MeasurableSet (GlobalTheory.SiegelSet.cone r c) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold GlobalTheory.SiegelSet.cone; first | fun_prop | continuity | measurability | simp_all | aesop)
