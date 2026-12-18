-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6947
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:35.788561+00:00
-- url     : https://prove2.me/submissions/2d737199-2af7-4b80-b520-ae2878668bd7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_39.hex_33.Thm_OAI_UniversalTensorSquare_sg1000
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [5,5,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1000 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
