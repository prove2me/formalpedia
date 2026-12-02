-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.antitone_increment
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:39:50.435785+00:00
-- url     : https://prove2.me/submissions/fb79ac01-5845-4ca6-bafa-30cc820c020a

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_4d.hex_c5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PathEqOfContentSequence
import Definitions.hex_54.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_AntitoneShapes
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Definitions.hex_1e.hex_53.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_MeasureSwapInvariant
import Definitions.hex_c7.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LemmaDSkeletonFour
import Theorems.hex_55.hex_3c.Thm_Formalism_CohomologicalDescent_LC_no_bad_tuple
import Theorems.hex_62.hex_ca.Thm_Formalism_CohomologicalDescent_LC_AntiStep_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution : AntiStep := by
  first
  | exact (Formalism.CohomologicalDescent.LC.AntiStep_of Formalism.CohomologicalDescent.LC.no_bad_tuple)
  | (intros; exact (Formalism.CohomologicalDescent.LC.AntiStep_of Formalism.CohomologicalDescent.LC.no_bad_tuple))
  | (apply Formalism.CohomologicalDescent.LC.AntiStep_of <;> first | assumption | infer_instance)
