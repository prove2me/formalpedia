-- Prove2me | solution 1 for NRR.TopBottomSeparator.bottom_not_mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:57.045792+00:00
-- url     : https://prove2.me/submissions/8c25bf0e-25c9-48cb-bdf2-94f36b9cdfe6

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Theorems.hex_b2.hex_e0.Thm_NRR_TopBottomSeparator_not_mem_carrier_of_mem_lower
import Theorems.hex_11.hex_5c.Thm_NRR_TopBottomSeparator_bottom_mem_lower

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.left) ∉ S.carrier :=
  S.not_mem_carrier_of_mem_lower (S.bottom_mem_lower x)
end NRR.TopBottomSeparator
