-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg34267
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:10:01.701146+00:00
-- url     : https://prove2.me/submissions/b438d1cb-385e-4388-a80a-daa9da24bdf1

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_59.hex_99.Thm_OAI_UniversalTensorSquare_sg17300

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,10,8,8,5,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17300

end UniversalTensorSquare
end
end OAI
