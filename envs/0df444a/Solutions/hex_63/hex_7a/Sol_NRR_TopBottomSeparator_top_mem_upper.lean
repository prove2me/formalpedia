-- Prove2me | solution 1 for NRR.TopBottomSeparator.top_mem_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:52:34.450757+00:00
-- url     : https://prove2.me/submissions/9ffaa873-3ebc-41b5-ac92-6f93d5bef785

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.right) ∈ S.upper :=
  S.top_subset_upper rfl
end NRR.TopBottomSeparator
