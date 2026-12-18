-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10992
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:50:00.936234+00:00
-- url     : https://prove2.me/submissions/ef3574af-07be-45b8-a5bb-7eb28ffc3622

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_58.Thm_OAI_UniversalTensorSquare_sg1202
import Theorems.hex_5e.hex_14.Thm_OAI_UniversalTensorSquare_sg1169

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,6,2,2,2,2,1] [8,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1202 _root_.OAI.UniversalTensorSquare.sg1169

end UniversalTensorSquare
end
end OAI
