-- Prove2me | solution 1 for NRR.TopBottomSeparator.mem_lower_or_upper_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:52:26.788195+00:00
-- url     : https://prove2.me/submissions/d8bf0a55-30a9-44ab-85ca-5de006fa8333

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) {z}
    (hz : z ∉ S.carrier) :
    z ∈ S.lower ∨ z ∈ S.upper := by
  have : z ∈ S.carrierᶜ := hz
  rw [S.compl_eq] at this
  exact this
end NRR.TopBottomSeparator
