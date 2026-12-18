-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36431
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:57.432705+00:00
-- url     : https://prove2.me/submissions/ae682c54-c885-4a47-ac73-3d6848c4e615

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_47.hex_29.Thm_OAI_UniversalTensorSquare_sg20537
import Theorems.hex_5d.hex_6c.Thm_OAI_UniversalTensorSquare_sg17448

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,7,6,6,5,5,4,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20537 _root_.OAI.UniversalTensorSquare.sg17448

end UniversalTensorSquare
end
end OAI
