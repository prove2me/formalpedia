-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.S7.continuous_toM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:03.149605+00:00
-- url     : https://prove2.me/submissions/d59aaa3c-9c3f-43fa-a851-77dea8e6af44

import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_43.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsClosedEmbeddingToM
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) : Continuous (fun g : UJ ε => toM g) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
