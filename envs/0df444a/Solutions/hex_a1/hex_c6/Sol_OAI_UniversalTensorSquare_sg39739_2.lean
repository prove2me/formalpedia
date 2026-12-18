-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39739
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:48.023903+00:00
-- url     : https://prove2.me/submissions/55a471a5-7e7b-418f-a60b-a63ee221ebea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_4d.Thm_OAI_UniversalTensorSquare_sg20713
import Theorems.hex_06.hex_62.Thm_OAI_UniversalTensorSquare_sg16321

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,7,5,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20713 _root_.OAI.UniversalTensorSquare.sg16321

end UniversalTensorSquare
end
end OAI
