-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9095
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:40.472698+00:00
-- url     : https://prove2.me/submissions/ff477064-437c-458e-81a0-4b205f612f7d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f3.hex_9a.Thm_OAI_UniversalTensorSquare_sg548
import Theorems.hex_c8.hex_0f.Thm_OAI_UniversalTensorSquare_sg2380

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,3,2,1,1,1,1,1,1,1,1] [6,4,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg548 _root_.OAI.UniversalTensorSquare.sg2380

end UniversalTensorSquare
end
end OAI
