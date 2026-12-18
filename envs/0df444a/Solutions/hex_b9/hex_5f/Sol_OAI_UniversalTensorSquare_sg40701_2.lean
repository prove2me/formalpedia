-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40701
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:22:49.373483+00:00
-- url     : https://prove2.me/submissions/f1520570-963e-4afd-9c29-0abcbaf696ea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_59.hex_9e.Thm_OAI_UniversalTensorSquare_sg20508
import Theorems.hex_17.hex_cc.Thm_OAI_UniversalTensorSquare_sg17693

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,8,8,8,6,6,4,3,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20508 _root_.OAI.UniversalTensorSquare.sg17693

end UniversalTensorSquare
end
end OAI
