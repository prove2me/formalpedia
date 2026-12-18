-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37055
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:15:04.121362+00:00
-- url     : https://prove2.me/submissions/4ee116e5-73b8-438e-89dd-e4af9449c3de

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a5.hex_f9.Thm_OAI_UniversalTensorSquare_sg20523
import Theorems.hex_f7.hex_b8.Thm_OAI_UniversalTensorSquare_sg17375

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,9,8,8,8,6,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20523 _root_.OAI.UniversalTensorSquare.sg17375

end UniversalTensorSquare
end
end OAI
