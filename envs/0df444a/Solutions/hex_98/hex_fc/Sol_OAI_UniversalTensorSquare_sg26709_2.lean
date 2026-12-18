-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26709
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:16.756859+00:00
-- url     : https://prove2.me/submissions/60b33a1a-8958-4da8-af8f-dc2a75d1024f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e1.hex_28.Thm_OAI_UniversalTensorSquare_sg8444
import Theorems.hex_b6.hex_9a.Thm_OAI_UniversalTensorSquare_sg10243

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,6,3,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8444 _root_.OAI.UniversalTensorSquare.sg10243

end UniversalTensorSquare
end
end OAI
