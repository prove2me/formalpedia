-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34180
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:09:56.420077+00:00
-- url     : https://prove2.me/submissions/c245cc93-ef9f-4e34-9ad2-97f1dc4da635

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_11.hex_e4.Thm_OAI_UniversalTensorSquare_sg17297

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,6,5,3,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17297

end UniversalTensorSquare
end
end OAI
