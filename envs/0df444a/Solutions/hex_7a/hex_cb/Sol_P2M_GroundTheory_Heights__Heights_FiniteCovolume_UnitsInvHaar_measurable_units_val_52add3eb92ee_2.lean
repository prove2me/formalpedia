-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_UnitsInvHaar_measurable_units_val_52add3eb92ee
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:40.715323+00:00
-- url     : https://prove2.me/submissions/020c1a4c-6ed9-4afc-8cb3-15ae8c37fdf3

import Mathlib
import Definitions.hex_00.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsUnitsInvHaar
import Definitions.hex_8c.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnitsInvHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open MeasureTheory Measure Set
open scoped ENNReal NNReal
noncomputable section
open GroundTheory.Heights₂.Heights.FiniteCovolume.UnitsInvHaar
variable {I : Type*} [Fintype I]
theorem solution : Measurable (Units.val : ℂˣ → ℂ) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
