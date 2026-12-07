-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.exp_zero_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:59.385132+00:00
-- url     : https://prove2.me/submissions/a4953d12-d4c5-4394-bd9c-94848ce2d10d

import Definitions.hex_2f.hex_c9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DefsRep
import Definitions.hex_2f.hex_25.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InPApplyEqZero
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem solution (X : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (((0 : ℝ) : ℂ) • X) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
