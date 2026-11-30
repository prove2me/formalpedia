-- Prove2me | solution 1 for NRR.TopBottomSeparator.vertical_path_intersects
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:56.8913+00:00
-- url     : https://prove2.me/submissions/9ef6ada8-f8d5-4c10-8a0a-f22c1a668104

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Theorems.hex_62.hex_83.Thm_NRR_TopBottomSeparator_exists_mem_fiber

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    (Set.range (SignedInterval.vertical X x) ∩ S.carrier).Nonempty := by
  obtain ⟨y, hy⟩ := S.exists_mem_fiber x
  exact ⟨(x, y), ⟨y, rfl⟩, hy⟩
end NRR.TopBottomSeparator
