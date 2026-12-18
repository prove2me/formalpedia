-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23619
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:51:17.284016+00:00
-- url     : https://prove2.me/submissions/6eda1457-5734-4345-a067-ddbe871fdf45

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_eb.hex_d8.Thm_OAI_UniversalTensorSquare_sg14086
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_0e.hex_84.Thm_OAI_UniversalTensorSquare_sg878

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,10,4,3,2,2,2,2,2,2,1] [10,10,4,4,2,2,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,6,3,2,2,2,2,2,2,2,1] [8,8,2,2,1,1,1,1,1,1,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14086 _root_.OAI.UniversalTensorSquare.sg13
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg878

end UniversalTensorSquare
end
end OAI
