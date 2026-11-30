-- Prove2me | solution 1 for NRR.TopBottomSeparator.signedDistance_left_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:28.034545+00:00
-- url     : https://prove2.me/submissions/aae14f64-bc07-42d6-a587-e94e847b62a3

import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Theorems.hex_08.hex_68.Thm_NRR_TopBottomSeparator_signedDistance_neg_of_mem_lower
import Theorems.hex_11.hex_5c.Thm_NRR_TopBottomSeparator_bottom_mem_lower


set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    S.signedDistance (x, SignedInterval.left) < 0 :=
  S.signedDistance_neg_of_mem_lower (S.bottom_mem_lower x)
end NRR.TopBottomSeparator
