-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4622
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:51.887821+00:00
-- url     : https://prove2.me/submissions/b759968c-97cc-47c4-b16f-7981e68f4606

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89
import Theorems.hex_5d.hex_69.Thm_OAI_UniversalTensorSquare_sg1416

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,2,2,1,1,1,1,1,1] [4,4,4,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg89 _root_.OAI.UniversalTensorSquare.sg1416

end UniversalTensorSquare
end
end OAI
