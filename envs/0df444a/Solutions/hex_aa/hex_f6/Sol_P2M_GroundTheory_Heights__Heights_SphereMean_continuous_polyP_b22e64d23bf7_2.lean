-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_SphereMean_continuous_polyP_b22e64d23bf7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:40.26577+00:00
-- url     : https://prove2.me/submissions/3c89ed64-adc6-448b-9e26-618bd2815363

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_3a.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SphereMeanCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Measure Set Real
noncomputable section
open GroundTheory.Heights₂.Heights.SphereMean
theorem solution (m : ℕ) : Continuous (polyP m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold polyP; first | fun_prop | continuity | measurability | simp_all | aesop)
