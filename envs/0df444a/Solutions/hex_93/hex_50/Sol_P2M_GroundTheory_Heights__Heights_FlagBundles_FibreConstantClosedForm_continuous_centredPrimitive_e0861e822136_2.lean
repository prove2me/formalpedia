-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_continuous_centredPrimitive_e0861e822136
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:49.378147+00:00
-- url     : https://prove2.me/submissions/4e9d1991-6a17-47ec-be13-baf5f072de86

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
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
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem solution (a : ℕ) : Continuous (centredPrimitive (Polynomial.X ^ a)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold centredPrimitive; try unfold Polynomial.X; first | fun_prop | continuity | measurability | simp_all | aesop)
