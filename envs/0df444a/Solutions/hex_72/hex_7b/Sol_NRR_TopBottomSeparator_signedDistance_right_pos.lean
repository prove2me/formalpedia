-- Prove2me | solution 1 for NRR.TopBottomSeparator.signedDistance_right_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:39.329774+00:00
-- url     : https://prove2.me/submissions/53064e92-3e8b-4104-a5c9-7d1ef49d6064

import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Theorems.hex_60.hex_0f.Thm_NRR_TopBottomSeparator_signedDistance_pos_of_mem_upper
import Theorems.hex_63.hex_7a.Thm_NRR_TopBottomSeparator_top_mem_upper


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
    0 < S.signedDistance (x, SignedInterval.right) :=
  S.signedDistance_pos_of_mem_upper (S.top_mem_upper x)
end NRR.TopBottomSeparator
