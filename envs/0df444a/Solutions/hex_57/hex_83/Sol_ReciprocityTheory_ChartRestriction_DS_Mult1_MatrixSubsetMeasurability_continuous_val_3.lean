-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.continuous_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:49.602191+00:00
-- url     : https://prove2.me/submissions/11d9ede6-aa43-4ed0-af61-95fc22992ee8

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
variable {k r : ℕ} {U : Set (Mat k r)}
variable {hU : IsClosedSubgroup U}
theorem solution : Continuous (fun g : SG hU => g.1) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
