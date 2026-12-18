-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32451
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:36.885305+00:00
-- url     : https://prove2.me/submissions/6e5259b9-1ff6-459e-8807-b30ac15b6fd7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6c.hex_c0.Thm_OAI_UniversalTensorSquare_sg20510
import Theorems.hex_65.hex_b8.Thm_OAI_UniversalTensorSquare_sg17213

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,9,3,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20510 _root_.OAI.UniversalTensorSquare.sg17213

end UniversalTensorSquare
end
end OAI
