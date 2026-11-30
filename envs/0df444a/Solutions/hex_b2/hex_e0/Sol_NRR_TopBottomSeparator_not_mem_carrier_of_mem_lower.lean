-- Prove2me | solution 1 for NRR.TopBottomSeparator.not_mem_carrier_of_mem_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:54:50.259825+00:00
-- url     : https://prove2.me/submissions/ee32a2ae-1ffd-43da-bbcb-96192f95167a

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Theorems.hex_b0.hex_a5.Thm_NRR_TopBottomSeparator_lower_subset_compl

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) {z}
    (hz : z ∈ S.lower) :
    z ∉ S.carrier :=
  S.lower_subset_compl hz
end NRR.TopBottomSeparator
