-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1162
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:31.562615+00:00
-- url     : https://prove2.me/submissions/d592b740-7db6-45ed-982b-67e241464141

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_41.hex_d4.Thm_OAI_UniversalTensorSquare_sg35
import Theorems.hex_a9.hex_07.Thm_OAI_UniversalTensorSquare_sg89

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1,1] [5,3,3] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg35 _root_.OAI.UniversalTensorSquare.sg89

end UniversalTensorSquare
end
end OAI
