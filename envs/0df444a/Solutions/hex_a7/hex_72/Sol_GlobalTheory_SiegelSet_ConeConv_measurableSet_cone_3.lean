-- Prove2me | solution 3 for GlobalTheory.SiegelSet.ConeConv.measurableSet_cone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:27:26.623134+00:00
-- url     : https://prove2.me/submissions/2bdcaedc-f920-43de-abe5-04d915f8b088

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeil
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
open GlobalTheory GlobalTheory.SiegelSet GlobalTheory.SiegelSet.ConeConv
theorem solution (r : ℕ) (c : ℝ) : MeasurableSet (GlobalTheory.SiegelSet.cone r c) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold GlobalTheory.SiegelSet.cone; first | fun_prop | continuity | measurability | simp_all | aesop)
