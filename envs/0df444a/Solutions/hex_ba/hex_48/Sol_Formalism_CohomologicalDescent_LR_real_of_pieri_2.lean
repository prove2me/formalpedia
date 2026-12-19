-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LR.real_of_pieri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:05:34.519285+00:00
-- url     : https://prove2.me/submissions/f44a0025-f92f-4007-b748-072991151de7

import Definitions.hex_31.hex_f4.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrjTransposeLift
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
import Definitions.hex_30.hex_c3.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrfcApplyWordAppendSingle
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Theorems.hex_80.hex_78.Thm_Formalism_CohomologicalDescent_LR_real_of_skeleton
import Theorems.hex_ea.hex_a5.Thm_Formalism_CohomologicalDescent_LR_coefficient_word
import Theorems.hex_ea.hex_7c.Thm_Formalism_CohomologicalDescent_LR_lower_triangular_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution : RealOfPieri :=
  fun hP hCol => real_of_skeleton coefficient_word lower_triangular_integral hP hCol
end Formalism.CohomologicalDescent.LR
