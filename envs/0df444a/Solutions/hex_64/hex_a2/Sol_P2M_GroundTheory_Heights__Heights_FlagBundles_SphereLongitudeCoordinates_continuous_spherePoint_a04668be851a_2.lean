-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_continuous_spherePoint_a04668be851a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:48.832253+00:00
-- url     : https://prove2.me/submissions/3b3215cf-9e27-4e7b-a7dd-ec222adc1700

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
theorem solution :
    Continuous fun p : ℝ × ℝ => spherePoint p.1 p.2 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold spherePoint; first | fun_prop | continuity | measurability | simp_all | aesop)
