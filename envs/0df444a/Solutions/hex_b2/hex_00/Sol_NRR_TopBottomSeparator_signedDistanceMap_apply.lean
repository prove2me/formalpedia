-- Prove2me | solution 1 for NRR.TopBottomSeparator.signedDistanceMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:37.086144+00:00
-- url     : https://prove2.me/submissions/77405deb-b0a6-469f-b880-df4389aa7413

import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_4f.hex_65.Def_NRR_Multivalued_Separator_Distance
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance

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
    (S : TopBottomSeparator X)
    (z : X × SignedInterval) :
    S.signedDistanceMap z = S.signedDistance z :=
  rfl
end NRR.TopBottomSeparator
