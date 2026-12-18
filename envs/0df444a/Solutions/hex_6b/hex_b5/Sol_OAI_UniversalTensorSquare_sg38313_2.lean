-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38313
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:29:27.626729+00:00
-- url     : https://prove2.me/submissions/0d6e98fe-171d-4f8b-87d9-ba552c8b3a11

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_38.hex_1b.Thm_OAI_UniversalTensorSquare_sg20505
import Theorems.hex_c4.hex_06.Thm_OAI_UniversalTensorSquare_sg13795

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,8,8,7,5,2,2,2,2,2,2] := by
  have h12 : RowSquare [11,9,3,2,2,1,1,1,1,1,1,1,1] [5,5,4,4,3,2,2,2,2,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg20505
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg13795

end UniversalTensorSquare
end
end OAI
