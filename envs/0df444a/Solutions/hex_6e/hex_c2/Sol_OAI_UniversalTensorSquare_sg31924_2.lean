-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31924
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:17.368867+00:00
-- url     : https://prove2.me/submissions/02a98da4-1f76-488a-9187-d46843022c44

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_22.hex_12.Thm_OAI_UniversalTensorSquare_sg15
import Theorems.hex_85.hex_8c.Thm_OAI_UniversalTensorSquare_sg15544
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [18,5,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,4] [8] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15 _root_.OAI.UniversalTensorSquare.sg15
  have h34 : RowSquare [8,6,4,3,2,2,2,2,2,2,1,1] [10,6,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg15544 _root_.OAI.UniversalTensorSquare.sg23
  exact rowSquare_join (by unfold RowJoin; decide) h12 h34

end UniversalTensorSquare
end
end OAI
