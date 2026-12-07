-- Prove2me | solution 2 for ReciprocityTheory.AnForm.R.projectiveLineLift_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:05:22.754034+00:00
-- url     : https://prove2.me/submissions/51184b2a-f472-4330-8d24-43ef3045ef3e

import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial OnePoint
noncomputable section
theorem solution (q : Σ _ : Unit, Fin 2) : homogeneousLift 1 q = if q.2 = 1 then 1 else X 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
