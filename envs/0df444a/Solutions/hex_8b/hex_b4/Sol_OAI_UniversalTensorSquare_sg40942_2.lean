-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40942
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:52.297372+00:00
-- url     : https://prove2.me/submissions/9a5e17de-4f5a-4358-af24-57a42038bbb3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_3f.hex_0b.Thm_OAI_UniversalTensorSquare_sg18086

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,9,7,7,7,7,4,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18086

end UniversalTensorSquare
end
end OAI
