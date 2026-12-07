-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.continuous_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:37:44.964328+00:00
-- url     : https://prove2.me/submissions/6c9f8676-3994-48c2-8b5c-fe79c2390b8f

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
