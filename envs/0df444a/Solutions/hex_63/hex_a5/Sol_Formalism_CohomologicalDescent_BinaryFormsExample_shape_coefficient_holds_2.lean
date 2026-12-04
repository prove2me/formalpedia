-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.shape_coefficient_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:26.863586+00:00
-- url     : https://prove2.me/submissions/cf4a4c98-f8cd-481d-8628-bbb8b196f0c4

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
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : ShapeCoeff := by
  intro A _ p i q lam2 tau htau
  have hm := shapePoly_monic lam2 tau
  have hd := natDegree_shapePoly_eq htau
  conv_rhs => rw [hm.as_sum, hd]
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
    Fin.sum_univ_eq_sum_range (fun a => (C (((shapePoly lam2 tau).coeff a : ℤ) : A) * X ^ a : A[X])) i]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  rfl
end Formalism.CohomologicalDescent.BinaryFormsExample
