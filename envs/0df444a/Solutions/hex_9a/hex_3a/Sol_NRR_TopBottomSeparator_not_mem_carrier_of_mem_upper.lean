-- Prove2me | solution 1 for NRR.TopBottomSeparator.not_mem_carrier_of_mem_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:54:51.372866+00:00
-- url     : https://prove2.me/submissions/58424110-2cd3-474b-95bc-832578ffbdb8

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Theorems.hex_e2.hex_89.Thm_NRR_TopBottomSeparator_upper_subset_compl

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) {z}
    (hz : z ∈ S.upper) :
    z ∉ S.carrier :=
  S.upper_subset_compl hz
end NRR.TopBottomSeparator
