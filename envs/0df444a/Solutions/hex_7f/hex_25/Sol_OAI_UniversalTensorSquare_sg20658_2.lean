-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg20658
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:31.357492+00:00
-- url     : https://prove2.me/submissions/ed57c20d-f9e3-4bda-a00b-8357dbb96fa9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1b.hex_10.Thm_OAI_UniversalTensorSquare_sg3258
import Theorems.hex_3e.hex_cc.Thm_OAI_UniversalTensorSquare_sg4352

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [9,8,2,2,2,1,1,1,1,1,1,1,1] [6,6,4,4,4,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg3258 _root_.OAI.UniversalTensorSquare.sg4352

end UniversalTensorSquare
end
end OAI
