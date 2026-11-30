-- Prove2me | solution 1 for NRR.TopBottomSeparator.mem_lower_iff_not_mem_upper_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:56.258253+00:00
-- url     : https://prove2.me/submissions/4e18e602-187f-4dda-b689-89f1c3753247

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Theorems.hex_60.hex_2f.Thm_NRR_TopBottomSeparator_mem_lower_or_upper_of_not_mem

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) {z}
    (hz : z ∉ S.carrier) :
    (z ∈ S.lower ↔ z ∉ S.upper) := by
  constructor
  · intro hl hu
    exact S.disjoint_lower_upper.le_bot ⟨hl, hu⟩
  · intro hu
    rcases S.mem_lower_or_upper_of_not_mem hz with hl | hu'
    · exact hl
    · exact absurd hu' hu
end NRR.TopBottomSeparator
