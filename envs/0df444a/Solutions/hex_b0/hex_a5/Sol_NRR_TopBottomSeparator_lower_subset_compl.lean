-- Prove2me | solution 1 for NRR.TopBottomSeparator.lower_subset_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:53:49.89606+00:00
-- url     : https://prove2.me/submissions/9e7592ce-5367-4dfc-b329-124ef847b577

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) :
    S.lower ⊆ S.carrierᶜ := by
  rw [S.compl_eq]
  exact Set.subset_union_left
end NRR.TopBottomSeparator
