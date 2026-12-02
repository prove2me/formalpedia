-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.shape_coefficient_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:27:37.915283+00:00
-- url     : https://prove2.me/submissions/d08e0503-36d3-4023-a307-1194687f46fe

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_43.hex_0b.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shapePoly_monic
import Theorems.hex_ee.hex_16.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_natDegree_shapePoly_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem solution : ShapeCoeff := by
  intro A _ p i q lam2 τ hτ
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hm : ((shapePoly lam2 τ).map (Int.castRingHom A)).Monic := (shapePoly_monic lam2 τ).map _
  have hd : ((shapePoly lam2 τ).map (Int.castRingHom A)).natDegree = i := by
    rw [(shapePoly_monic lam2 τ).natDegree_map, natDegree_shapePoly_eq hτ]
  conv_rhs => rw [hm.as_sum, hd]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  simp [coeff_map]

