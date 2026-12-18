-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7099
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:12.997327+00:00
-- url     : https://prove2.me/submissions/19093792-e5cf-4a16-bf13-af224b044532

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e4.hex_83.Thm_OAI_UniversalTensorSquare_sg1379
import Theorems.hex_72.hex_22.Thm_OAI_UniversalTensorSquare_sg590

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [5,5,5,4,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1379 _root_.OAI.UniversalTensorSquare.sg590

end UniversalTensorSquare
end
end OAI
