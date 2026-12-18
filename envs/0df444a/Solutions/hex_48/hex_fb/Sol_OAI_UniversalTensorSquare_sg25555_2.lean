-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25555
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:29:33.485469+00:00
-- url     : https://prove2.me/submissions/dcf71379-04ed-4e66-a2ce-cc0532357e90

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b2.hex_3e.Thm_OAI_UniversalTensorSquare_sg8648
import Theorems.hex_9f.hex_2c.Thm_OAI_UniversalTensorSquare_sg9802

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,6,6,5,4,4,3,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8648 _root_.OAI.UniversalTensorSquare.sg9802

end UniversalTensorSquare
end
end OAI
