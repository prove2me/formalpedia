-- Prove2me | solution 2 for QEC.Locality.totalEdgeActive_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:47.753395+00:00
-- url     : https://prove2.me/submissions/3369efe2-d6d0-4ca9-90d6-267a63edb9e6

import Definitions.hex_33.hex_99.Def_QEC_Locality_CorrectablePartition_EdgeDivision
import Definitions.hex_33.hex_fb.Def_QEC_Locality_SeparatorProfile_EdgeDivision
set_option autoImplicit false
open QEC QEC.Locality
universe u w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution : totalEdgeActive.card = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
