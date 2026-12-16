-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1650
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:38.168109+00:00
-- url     : https://prove2.me/submissions/6cf2d4c3-d87c-468d-bc4b-aaf1532fe769

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_03.Thm_OAI_UniversalTensorSquare_sg61

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,2,2] [1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg61 _root_.OAI.UniversalTensorSquare.sg61

end UniversalTensorSquare
end
end OAI
