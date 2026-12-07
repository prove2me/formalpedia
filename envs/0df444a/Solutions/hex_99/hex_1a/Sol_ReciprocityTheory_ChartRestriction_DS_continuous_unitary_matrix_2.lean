-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.continuous_unitary_matrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:54:16.206065+00:00
-- url     : https://prove2.me/submissions/18e06c7b-cd95-4bd5-8b4f-578430194f2a

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_31.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SquareIntegrableInnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) :
    Continuous (fun y : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat y) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
