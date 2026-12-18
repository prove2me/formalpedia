-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31464
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:05:19.787617+00:00
-- url     : https://prove2.me/submissions/582f0f3d-e908-4538-ad67-b3d1ea9fd83d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_83.Thm_OAI_UniversalTensorSquare_sg8477
import Theorems.hex_6e.hex_8f.Thm_OAI_UniversalTensorSquare_sg10303

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [11,6,6,6,4,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8477 _root_.OAI.UniversalTensorSquare.sg10303

end UniversalTensorSquare
end
end OAI
