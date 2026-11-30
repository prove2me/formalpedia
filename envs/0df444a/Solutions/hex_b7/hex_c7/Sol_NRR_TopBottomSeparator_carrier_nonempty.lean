-- Prove2me | solution 1 for NRR.TopBottomSeparator.carrier_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:54.550044+00:00
-- url     : https://prove2.me/submissions/818ab717-548a-41fd-b6c8-8c4baa4a6896

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Theorems.hex_62.hex_83.Thm_NRR_TopBottomSeparator_exists_mem_fiber

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    [Nonempty X] (S : TopBottomSeparator X) :
    S.carrier.Nonempty := by
  obtain ⟨y, hy⟩ := S.exists_mem_fiber (Classical.arbitrary X)
  exact ⟨(Classical.arbitrary X, y), hy⟩
end NRR.TopBottomSeparator
