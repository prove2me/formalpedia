-- Prove2me | solution 2 for APFPaper1.RecordOccupant.Parity.turnover_keeps_pair_relations
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:49.498489+00:00
-- url     : https://prove2.me/submissions/b667795d-05d3-454f-abe5-b9d86f811f97

import Definitions.hex_cb.hex_cb.Def_APFPaper1_RecordOccupant_three_way_relation_Vocabulary
import Definitions.hex_75.hex_37.Def_APFPaper1_RecordOccupant_sections_and_free_moves_Vocabulary
import Theorems.hex_0a.hex_5c.Thm_APFPaper1_RecordOccupant_Triangle_three_cannot_be_kept

set_option autoImplicit false

namespace APFPaper1.RecordOccupant.Parity
end APFPaper1.RecordOccupant.Parity
open APFPaper1
open APFPaper1.RecordOccupant
open APFPaper1.RecordOccupant.Parity
open Triangle
theorem solution (x : Corner → Bool) (d e : Corner) :
    ((!x d) = (!x e)) ↔ x d = x e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
