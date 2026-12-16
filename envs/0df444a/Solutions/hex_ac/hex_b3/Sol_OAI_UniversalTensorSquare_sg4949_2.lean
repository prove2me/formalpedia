-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4949
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:23:56.731013+00:00
-- url     : https://prove2.me/submissions/180facd3-73a1-4789-bd64-b26184b229fe

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74
import Theorems.hex_be.hex_06.Thm_OAI_UniversalTensorSquare_sg1332

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,3,2,1,1,1] [3,3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg74 _root_.OAI.UniversalTensorSquare.sg1332

end UniversalTensorSquare
end
end OAI
