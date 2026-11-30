-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.eval_monic_sum_C_mul_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:51.330403+00:00
-- url     : https://prove2.me/submissions/5197d690-d269-44c1-9eb0-4b2d91f6eb4c

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {K : Type} [CommRing K] (n : ℕ) (χ : Fin n → K) (w : K) :
    (X ^ n + ∑ a : Fin n, C (χ a) * X ^ a.val : K[X]).eval w = w ^ n + ∑ a : Fin n, χ a * w ^ a.val := by
  simp [eval_finsetSum]
end Formalism.CohomologicalDescent.BinaryFormsExample
