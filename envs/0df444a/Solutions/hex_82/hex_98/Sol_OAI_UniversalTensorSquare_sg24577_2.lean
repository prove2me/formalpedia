-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24577
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:50:01.669481+00:00
-- url     : https://prove2.me/submissions/a5153505-8dc5-460a-82cb-87c4b62811f6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_61.hex_c9.Thm_OAI_UniversalTensorSquare_sg4622
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_fe.hex_6f.Thm_OAI_UniversalTensorSquare_sg6996

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,3,3,3,3,3,2,2,2] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [5,5,5,2,2,2,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4622 _root_.OAI.UniversalTensorSquare.sg74
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6996

end UniversalTensorSquare
end
end OAI
